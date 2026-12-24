import SFT.Filler.CurvesInQ

/-!
# The strong bundle and the Cauchy–Riemann section over the space of maps into `ℝ × Q` near a broken periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28, 3.7.1, Section 3.8; *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147),
Section 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 2.6.4, 3.1.4, 3.1.6.

`P = ([γ], T, k)` is a periodic orbit in `Q`, `D` a disk pair, `Y_D(ℝ × Q, γ̄)` the M-polyfold of Theorem 3.28 (`yqPolyfold`).

* `aDQ`: the gluing parameter `ā : Y_D(ℝ × Q) → {|a| < 1/4}`; the strong bundle is `GBun`, `𝓔 = ā^* X₀^{2,δ}`.  An element of the fibre over `y` is a section `ξ` of class `H^{2,δ}` with
  values in `ℝ × ℝⁿ`; at the maps with values in `ℝ × U` it is a field of (0,1)-forms for `J̃` along the curve of `y`, by means of `id × dΦ` (`FormOf`, `exists_formOf`, `FormOf.unique`).
* **`dbarQ`**: the section `y ↦ ∂̄_J̃ y`; **`dbarQ_glued`**, **`dbarQ_node`**: its field of (0,1)-forms is `½(dw + J̃(w) ∘ dw ∘ i)`; **`isScSmoothOn_dbarQ`**: it is sc-smooth on `valQ O`;
  **`dbarQ_eq_zero_iff`**: its zeros are the `J̃`-holomorphic curves.
* **`exists_dbarQChart`**: at every smooth broken curve with values in `ℝ × O` there are a strong bundle chart and a filled version of `∂̄_J̃` (the operator `SpliceFiller.fill`), and the zeros
  of the filled section are exactly the points of the chart whose curves are `J̃`-holomorphic.
* **`cauchyRiemann_orbit`**: these statements together, on the set of the maps with values in `ℝ × U`, `U` the tube.

**The open set of maps.**  All statements on `∂̄_J̃` are on the open set of the maps of the disk pair whose values lie in `ℝ × U`, where `U` is a tube around the orbit on which `Φ` is defined.
The disk pair is a neighbourhood of a pair of punctures, and this is a condition on the size of the disks.  Whole curves, which need not have values in the tube away from the necks, are treated
by the localization of `SFT.Building.EndLocalization`.  In Sections 2 and 3 `O ⊆ U` is
the open set of a `TubeData`; every map with values in `ℝ × U` has values in `ℝ × O` for such an `O` (`exists_compact_valQ`, `exists_tubeData`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [HasProperEmbedding E Q] {n n' N : ℕ}

/-! ## 1. The gluing parameter -/

section Par

variable {D : DiskPair} {o : WeightedOrbit 𝓘(ℝ, E) Q} (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- **`ā : Y_D(ℝ × Q, γ̄) → {|a| < 1/4}`** in the coordinate of the decorations `(x₀, y₀)`. -/
def aDQ (y : YQ D o) : glDisc := GluePar.chart x₀ y₀ (aQ y)

@[simp] lemma coe_aDQ (y : YQ D o) : (aDQ x₀ y₀ y : ℂ) = GluePar.coord x₀ y₀ (aQ y) := rfl

/-- `ā` is sc-smooth. -/
theorem isScSmoothMap_aDQ : (yqPolyfold D o).IsScSmoothMap discPolyfold (aDQ (o := o) x₀ y₀) := by
  have h := IsScSmoothOn.comp (isScSmoothMap_aD (o := o.emb (chosenEmb_spec E Q)) isCutoff_stdCutoff x₀ y₀)
    (isScSmoothMap_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) (mapsTo_univ _ _)
  exact h.congr fun y _ => congrArg (GluePar.chart x₀ y₀) (aBarY_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff y)

theorem isScSmoothMap_coe_aDQ : (yqPolyfold D o).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) fun y => (aDQ (o := o) x₀ y₀ y : ℂ) := by
  have h := IsScSmoothOn.comp (isScSmoothMap_coord_aBarY (o := o.emb (chosenEmb_spec E Q)) isCutoff_stdCutoff x₀ y₀)
    (isScSmoothMap_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff) (mapsTo_univ _ _)
  exact h.congr fun y _ => congrArg (GluePar.coord x₀ y₀) (aBarY_embQ (chosenEmb_spec E Q) isCutoff_stdCutoff y)

end Par

/-! ## 2. The section -/

section Section

variable [Nonempty Q] {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ}
  (h0 : 0 < δ 0) (hmono : StrictMono δ) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) (T : TubeData c φ)
  {H : StableHamiltonian E Q n'} (J : H.CompatibleJ) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)}
  {D : DiskPair} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

variable (P) in
/-- The strong bundle `𝓔 = ā^* X₀^{2,δ}(ℝ × ℝⁿ)` over `Y_D(ℝ × Q, γ̄)`. -/
abbrev QBun (n : ℕ) : StrongBundle (yqPolyfold D (P.weighted h0 hmono)) (Gproj 2 δ h0.le hmono (Fin n) hβ (aDQ (o := P.weighted h0 hmono) x₀ y₀)) :=
  GBun 2 δ h0.le hmono (Fin n) hβ (isScSmoothMap_aDQ (o := P.weighted h0 hmono) x₀ y₀)

open Classical in
/-- **The principal part of `∂̄_J̃`**: the `ξ` with `IsCRQ`, if there is one. -/
def crQ (y : YQ D (P.weighted h0 hmono)) : (pairSc 2 δ h0.le hmono (Option (Fin n))) 0 :=
  if h : ∃ ξ, IsCRQ h0 hmono J hβ x₀ y₀ c y ξ then h.choose else 0

/-- **The Cauchy–Riemann section `∂̄_J̃`** of `𝓔`. -/
def dbarQ (y : YQ D (P.weighted h0 hmono)) : GTot 2 δ h0.le hmono (Fin n) hβ (aDQ (o := P.weighted h0 hmono) x₀ y₀) := ptG y (crQ c h0 hmono J hβ x₀ y₀ y)

variable {J}

/-- On the maps with values in `ℝ × O`, the principal part is that of the image in `Y_D(ℝ × ℝⁿ)`. -/
theorem crQ_eq (hA : ContDiff ℝ ∞ A) (hP : IsReebOrbit H P) (hE : c.Extends J A) {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) :
    crQ c h0 hmono J hβ x₀ y₀ y = crY hβ x₀ y₀ A (T.push hγ hi h0 hmono hφ hβ y) := by
  have h1 := isCR_crY c hi h0 hmono hA hP hγ hE hβ x₀ y₀ (T.push hγ hi h0 hmono hφ hβ y)
  have h2 : ∃ ξ, IsCRQ h0 hmono J hβ x₀ y₀ c y ξ := ⟨_, (isCR_push_iff hγ hi h0 hmono hφ T hβ x₀ y₀ hE hy _).1 h1⟩
  rw [crQ, dif_pos h2]
  exact ((isCR_push_iff hγ hi h0 hmono hφ T hβ x₀ y₀ hE hy _).2 h2.choose_spec).unique hβ x₀ y₀ h1

include hγ hi hφ in
/-- `crQ` represents `∂̄_J̃` of the curve of `y`. -/
theorem isCRQ_crQ (hA : ContDiff ℝ ∞ A) (hP : IsReebOrbit H P) (hE : c.Extends J A) {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) :
    IsCRQ h0 hmono J hβ x₀ y₀ c y (crQ c h0 hmono J hβ x₀ y₀ y) := by
  rw [crQ_eq hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE hy]
  exact (isCR_push_iff hγ hi h0 hmono hφ T hβ x₀ y₀ hE hy _).1 (isCR_crY c hi h0 hmono hA hP hγ hE hβ x₀ y₀ _)

include hγ hi hφ in
/-- **The values of `∂̄_J̃` for `r(y) > 0`**: the field of (0,1)-forms of `⊕̂_a(crQ y)` is `½(dw + J̃(w) ∘ dw ∘ i)`, `w` the curve of `y`. -/
theorem dbarQ_glued (hA : ContDiff ℝ ∞ A) (hP : IsReebOrbit H P) (hE : c.Extends J A) {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) (hr : 0 < (rQ y : ℝ)) :
    (∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (aDQ x₀ y₀ y)) → DiffQ (E := E) (readQ x₀ y₀ y) z) ∧
      FormOf c J (Ioo 0 (glLength (aDQ x₀ y₀ y))) (readQ x₀ y₀ y) ((SFT.Orbit.modZ 2 δ h0.le hmono (glLength (aDQ x₀ y₀ y))).vfn
        (SFT.Orbit.glueZ 2 δ h0.le hmono hβ (glLength (aDQ x₀ y₀ y)) (glTwist (aDQ x₀ y₀ y)) 0 (crQ c h0 hmono J hβ x₀ y₀ y))) (dbarJ J (readQ x₀ y₀ y)) := by
  have h := (isCRQ_crQ hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE hy).glued hr
  exact ⟨h.mono fun z e hz => (e hz).1, h.mono fun z e hz => ⟨isForm01_dbarJ J _ z, (e hz).2⟩⟩

include hγ hi hφ in
/-- **The values of `∂̄_J̃` at a broken curve** `u`: the two components of `crQ` are the fields of (0,1)-forms `½(dw + J̃(w) ∘ dw ∘ i)` of the two maps. -/
theorem dbarQ_node (hA : ContDiff ℝ ∞ A) (hP : IsReebOrbit H P) (hE : c.Extends J A) {u : ZQ D (P.weighted h0 hmono)} (hy : YQ.node u ∈ valQ T.O) :
    ((∀ᵐ z ∂cyl, z.1 ∈ Ioi (0 : ℝ) → DiffQ (E := E) (readPQ x₀ u.1.1) z) ∧ ∀ᵐ z ∂cyl, z.1 ∈ Iio (0 : ℝ) → DiffQ (E := E) (readNQ y₀ u.1.2.2) z) ∧
      FormOf c J (Ioi 0) (readPQ x₀ u.1.1) ((SFT.Orbit.modP 2 δ h0.le hmono).vfn (m := 0) (crQ c h0 hmono J hβ x₀ y₀ (YQ.node u)).1) (dbarJ J (readPQ x₀ u.1.1)) ∧
      FormOf c J (Iio 0) (readNQ y₀ u.1.2.2) ((SFT.Orbit.modN 2 δ h0.le hmono).vfn (m := 0) (crQ c h0 hmono J hβ x₀ y₀ (YQ.node u)).2) (dbarJ J (readNQ y₀ u.1.2.2)) := by
  obtain ⟨h1, h2⟩ := (isCRQ_crQ hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE hy).node u rfl
  exact ⟨⟨h1.mono fun z e hz => (e hz).1, h2.mono fun z e hz => (e hz).1⟩, h1.mono fun z e hz => ⟨isForm01_dbarJ J _ z, (e hz).2⟩,
    h2.mono fun z e hz => ⟨isForm01_dbarJ J _ z, (e hz).2⟩⟩

include hγ hi hφ in
/-- **The zeros of `∂̄_J̃` are the `J̃`-holomorphic curves.** -/
theorem dbarQ_eq_zero_iff (hn : n = finrank ℝ E) (hA : ContDiff ℝ ∞ A) (hP : IsReebOrbit H P) (hE : c.Extends J A) {y : YQ D (P.weighted h0 hmono)} (hy : y ∈ valQ T.O) :
    dbarQ c h0 hmono J hβ x₀ y₀ y = ptG y 0 ↔ IsHolQ J x₀ y₀ y := by
  have h := isCRQ_crQ hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE hy
  rw [← isCRQ_zero_iff h0 hmono hβ x₀ y₀ hφ T hn hy]
  constructor
  · intro e
    have h1 : crQ c h0 hmono J hβ x₀ y₀ y = 0 := ptG_injOn (a := aDQ (o := P.weighted h0 hmono) x₀ y₀) (z := y) (ξ := crQ c h0 hmono J hβ x₀ y₀ y) (ξ' := 0) h.rho
      (map_zero (rhoOp 2 δ h0.le hmono hβ (aDQ (o := P.weighted h0 hmono) x₀ y₀ y : ℂ) 0)) e
    rwa [h1] at h
  · intro h'
    have h1 := (isCR_push_iff hγ hi h0 hmono hφ T hβ x₀ y₀ hE hy _).2 h
    have h2 := (isCR_push_iff hγ hi h0 hmono hφ T hβ x₀ y₀ hE hy _).2 h'
    exact congrArg (ptG y) (h1.unique hβ x₀ y₀ h2)

include hγ hi hφ in
/-- **`∂̄_J̃` is sc-smooth** on the open set of the maps with values in `ℝ × O`. -/
theorem isScSmoothOn_dbarQ (hA : ContDiff ℝ ∞ A) (hP : IsReebOrbit H P) (hE : c.Extends J A) :
    (yqPolyfold D (P.weighted h0 hmono)).IsScSmoothOn (QBun P h0 hmono hβ x₀ y₀ n).toMPolyfold0 (dbarQ c h0 hmono J hβ x₀ y₀) (valQ T.O) := by
  have hO := isOpen_valQ (D := D) (o := P.weighted h0 hmono) T.isOpen (mem_weighted_cls hγ h0 hmono) T.mem
  refine isScSmoothOn_ptG _ ((isScSmoothMap_coe_aDQ x₀ y₀).mono hO (subset_univ _)) ?_
  exact ((IsScSmoothOn.comp (isScSmoothMap_crY c hi h0 hmono hA hP hγ hE hβ x₀ y₀) (T.isScSmoothMap_push hγ hi h0 hmono hφ hβ) (mapsTo_univ _ _)).mono hO (subset_univ _)).congr
    fun y hy => (crQ_eq hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE hy).symm

end Section

/-! ## 3. The filled version -/

section Smooth

/-- A broken curve is a smooth point of `Y` only if it is a smooth point of `Z_D`. -/
lemma smooth_of_node {n : ℕ} {D : DiskPair} {o : WOrbitRN n} {β : ℝ → ℝ} (hβ : IsCutoff β) {u : ZD D o} (h : YD.node hβ u ∈ (yPolyfold D o hβ).smoothSet) :
    u ∈ (zdPolyfold D o).smoothSet := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  have h1 := IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D o)) (isScSmoothOn_corK hβ hγ₀ A) (mapsTo_univ _ _)
  exact mem_iInter.2 fun m => h1.mapsTo_levelSet m ⟨node_mem_wSet hβ hγ₀ A u, mem_iInter.1 h m⟩

end Smooth

section Filled

variable [Nonempty Q] {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ}
  (h0 : 0 < δ 0) (hmono : StrictMono δ) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) (T : TubeData c φ)
  {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) {D : DiskPair} {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4)
  (hF : ∀ v ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∩ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).C, (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a v ≠ 0 →
    (c.neck γ.2 hA (k_ne_zero P) P.T p₀).IsoAt (ℓ := 2) le_rfl δ h0.le hmono hβ v)
  {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m))
  {Ω : Set (((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)}
  {R : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 →
    ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0}
  {g : YD D (orbitRN P c hi h0 hmono) hβ → YQ D (P.weighted h0 hmono)}
  {W : Set (YQ D (P.weighted h0 hmono))}
  {F : YD D (orbitRN P c hi h0 hmono) hβ → ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0}
  (h : RetractData (yqPolyfold D (P.weighted h0 hmono))
    (((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF).C ×ˢ univ) Ω R (fun x => g (glueO P c hi h0 hmono D hβ p₀ h₀ x)) W
      fun y => F (T.push hγ hi h0 hmono hφ hβ y))
  {V : Set ((ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0)}

include hh in
/-- **The splitting** which gives the strong bundle chart over a chart of `Y_D(ℝ × Q)`. -/
theorem spliceSplit_orbitQ (hV : IsOpen V) (hV1 : ∀ x ∈ V, x.1.1 < 1)
    (hO : ∀ x, x ∈ h.chart.model.O ↔ x ∈ ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF).cdom V h₀ ∧
      StrongRetr.r (((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF).retr h₀) x = x)
    (hFW : ∀ y ∈ W, glueO P c hi h0 hmono D hβ p₀ h₀ (F (T.push hγ hi h0 hmono hφ hβ y)) = T.push hγ hi h0 hmono hφ hβ y) :
    SpliceSplit Metric.isOpen_ball zeroD (isScSmoothMap_aDQ (o := P.weighted h0 hmono) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec))
      (QBun P h0 hmono hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) n)
      ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).spliceFiller le_rfl δ h0 hmono hβ hF) h V h₀ repG ptG where
  quadrant := isPartialQuadrant_nonneg
  isOpen := hV
  smooth_h₀ := hh
  mem_O := hO
  smooth_k := (isStrongBundleMapOn_repG (hβ := hβ) (isScSmoothMap_aDQ (o := P.weighted h0 hmono) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec))).mono h.smooth_F.isOpen (subset_univ _)
  smooth_l := (isStrongBundleMapOn_ptG (hβ := hβ) (isScSmoothMap_aDQ (o := P.weighted h0 hmono) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec))).mono h.smooth_F.isOpen (subset_univ _)
  l_k := fun e _ => ptG_repG e
  k_l := fun y hy ξ => by
    have h1 := (hO (F (T.push hγ hi h0 hmono hφ hβ y))).1 (h.chart.mapsTo_model y hy)
    have h3 := aD_glueO (P := P) c hi h0 hmono hA hβ (D := D) p₀ h₀ (F (T.push hγ hi h0 hmono hφ hβ y))
      ⟨h1.1.1, hV1 (SpliceFiller.tr h₀ (F (T.push hγ hi h0 hmono hφ hβ y))) h1.1.2.2.1⟩ h1.1.2.1
    rw [hFW y hy] at h3
    have h4 : (aDQ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) y : ℂ) = _ :=
      (congrArg (GluePar.coord _ _) (T.aBarY_push hγ hi h0 hmono hφ hβ y)).symm.trans h3
    exact (repG_ptG y ξ).trans (congrArg (fun a : ℂ => rhoOp 2 δ h0.le hmono hβ a 0 ξ) h4)

variable {H : StableHamiltonian E Q n'} {J : H.CompatibleJ}

/-- **The strong bundle chart at a broken curve in `ℝ × Q`.**  Let `P = ([γ], T, k)` be a periodic orbit of `H`, `(U, Φ)` an `OrbitChart` with `Φ ∘ γ` injective, `dim Q = n`, `𝐉 = A` an
extension of `J̃` to `ℝ × ℝⁿ`, `δ` the weights of a weight sequence, and `u₀` a broken curve which is a smooth point and has values in `ℝ × O`, `O ⊆ U` the open set of `T`.
There are `p₀` and a smooth `h₀` with `(Id × Φ) ∘ u₀ = q_{p₀} + h₀`, and data `h, V` of a chart `h.chart` of `Y_D(ℝ × Q)` centred at `(0, u₀)`, whose domain is contained in the set of the maps with
values in `ℝ × O`, such that for the strong bundle chart `G.chart` over it:

* the principal part of `∂̄_J̃` is `crSec`;
* `SpliceFiller.fill` is a filled version of it;
* the zeros of the filled section are the points of the image of the chart whose curves are `J̃`-holomorphic, for `J̃` itself. -/
theorem exists_dbarQChart (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) (hn : n = finrank ℝ E)
    (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (w : WeightSequence J) (D : DiskPair) (hβ : IsCutoff β) (hφ : IsProperEmbedding E φ) (T : TubeData c φ) :
    let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
    let h0 : 0 < δ 0 := (w.δ 0).pos _
    let hmono : StrictMono δ := w.strictMono _
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    ∀ u₀ : ZQ D (P.weighted h0 hmono), YQ.node u₀ ∈ (yqPolyfold D (P.weighted h0 hmono)).smoothSet → YQ.node u₀ ∈ valQ T.O →
    ∃ (p₀ : Par4) (h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0), (∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m)) ∧
      YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) = T.push hγ hi h0 hmono hφ hβ (YQ.node u₀) ∧
      let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
      ∃ (hF : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → N.IsoAt le_rfl δ h0.le hmono hβ v),
        let S := N.spliceFiller le_rfl δ h0 hmono hβ hF
        ∃ (Ω : Set (((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0))
          (R : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 →
            ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
          (π : ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0 → YQ D (P.weighted h0 hmono))
          (W : Set (YQ D (P.weighted h0 hmono)))
          (F : YQ D (P.weighted h0 hmono) → ((ScBanach.const (ℝ × Par4)).prod (pairSc 3 δ h0.le hmono (Option (Fin n)))) 0)
          (h : RetractData (yqPolyfold D (P.weighted h0 hmono)) (S.C ×ˢ univ) Ω R π W F)
          (V : Set ((ℝ × Par4) × (pairSc 3 δ h0.le hmono (Option (Fin n))) 0))
          (G : SpliceSplit Metric.isOpen_ball zeroD (isScSmoothMap_aDQ (o := P.weighted h0 hmono) x₀ y₀) (QBun P h0 hmono hβ x₀ y₀ n) S h V h₀ repG ptG)
          (h0U : (0 : G.chart.φ.model.E 0) ∈ G.chart.U),
          (QBun P h0 hmono hβ x₀ y₀ n).IsChart G.chart ∧ YQ.node u₀ ∈ G.chart.φ.source ∧ G.chart.φ (YQ.node u₀) = 0 ∧ G.chart.φ.source ⊆ valQ T.O ∧
          (∀ x ∈ G.chart.φ.model.O, T.push hγ hi h0 hmono hφ hβ (G.chart.φ.symm x) = glueO P c hi h0 hmono D hβ p₀ h₀ x) ∧
          (∀ x ∈ G.chart.φ.model.O, G.chart.principal (dbarQ c h0 hmono J hβ x₀ y₀) x = orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x)) ∧
          IsFilledVersion G.chart.relOpen G.chart.isRetraction h0U (G.chart.principal (dbarQ c h0 hmono J hβ x₀ y₀)) (S.fill (orbCR P c h0 hmono hA p₀ hβ) h₀) ∧
          ∀ x ∈ G.chart.U, S.fill (orbCR P c h0 hmono hA p₀ hβ) h₀ x = 0 ↔ x ∈ G.chart.φ.model.O ∧ IsHolQ J x₀ y₀ (G.chart.φ.symm x) := by
  intro δ h0 hmono x₀ y₀ u₀ hs hu
  have : Nonempty (YQ D (P.weighted h0 hmono)) := ⟨YQ.node u₀⟩
  have hsm : YD.node hβ ((T.mapF hγ hi h0 hmono hφ).mapZD D (embZ hφ u₀)) ∈ (yPolyfold D (orbitRN P c hi h0 hmono) hβ).smoothSet :=
    mem_iInter.2 fun m => (T.isScSmoothMap_push hγ hi h0 hmono hφ hβ).mapsTo_levelSet m (mem_iInter.1 hs m)
  obtain ⟨p₀, h₀, hh, he⟩ := exists_cenZD_eq c hi h0 hmono D (smooth_of_node hβ hsm)
  have hpush : YD.node hβ (cenZD P c hi h0 hmono D p₀ h₀) = T.push hγ hi h0 hmono hφ hβ (YQ.node u₀) := congrArg (YD.node hβ) he
  have hd := T.isScDiffeoOn_push (D := D) hγ hi h0 hmono hφ hβ
  refine ⟨p₀, h₀, hh, hpush, ?_⟩
  intro N
  obtain ⟨hF, hall⟩ := exists_orbitFilledChart hP hγ c hi hn hA hE w D hβ p₀
  refine ⟨hF, ?_⟩
  intro S
  obtain ⟨Ω, R, W, F, h, V, hV, hm, hW, hV1, -, hnode, hF0, hO, hCR, hfill, hzero⟩ := hall hh hd.isScSmoothOn_inv.isOpen (by rw [hpush]; exact hd.mapsTo hu)
  obtain ⟨Ω', h', -, hOO⟩ := h.transport hd hW ⟨_, hnode⟩
  have hO' : ∀ x, x ∈ h'.chart.model.O ↔ x ∈ S.cdom V h₀ ∧ StrongRetr.r (S.retr h₀) x = x := fun x => by rw [hOO]; exact hO x
  have G := spliceSplit_orbitQ hγ c hi h0 hmono hφ T hA hβ p₀ hF hh h' hV hV1 hO' fun y hy => (h.F_mem _ hy.2).2.2
  have hback : ∀ x ∈ h'.chart.model.O, glueO P c hi h0 hmono D hβ p₀ h₀ x ∈ valSet hβ (phiRN c '' T.O) := fun x hx => by
    rw [hOO] at hx; exact hW hx.2.1
  have hb1 := fun x hx => hd.right_inv _ (hback x hx)
  have hb2 := fun x hx => hd.mapsTo_inv (hback x hx)
  have hprin : ∀ x ∈ h'.chart.model.O, repG (dbarQ c h0 hmono J hβ x₀ y₀ (T.back hγ hi h0 hmono hφ hβ (glueO P c hi h0 hmono D hβ p₀ h₀ x))) =
      orbCR P c h0 hmono hA p₀ hβ (SpliceFiller.tr h₀ x) := fun x hx => by
    have g1 := crQ_eq hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE (hb2 x hx)
    rw [hb1 x hx] at g1
    have g2 := isCRQ_crQ hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE (hb2 x hx)
    exact (repG_ptG _ _).trans (g2.rho.trans (g1.trans (hCR x ((hO' x).1 hx).1).crY_eq))
  refine ⟨Ω', R, _, _, _, h', V, G, SpliceFiller.zero_mem (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).2 (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 hm
    (projOp_neck_zero hβ c γ.2 hA (k_ne_zero P) P.T p₀ h0.le hmono (by omega) h₀), G.isChart, ⟨hu, ?_⟩, ?_, inter_subset_left, hb1, hprin, G.isFilledVersion hfill hprin, fun x hx => ?_⟩
  · change T.push hγ hi h0 hmono hφ hβ (YQ.node u₀) ∈ W
    rw [← hpush]; exact hnode
  · exact (congrArg F hpush).symm.trans hF0
  · refine (hzero x hx).trans ?_
    change x ∈ h.chart.model.O ∧ _ ↔ x ∈ h'.chart.model.O ∧ _
    rw [← hOO]
    refine and_congr_right fun hx' => ?_
    have g3 := (isCR_push_iff hγ hi h0 hmono hφ T hβ x₀ y₀ hE (hb2 x hx') 0).trans (isCRQ_zero_iff h0 hmono hβ x₀ y₀ hφ T hn (hb2 x hx'))
    rw [hb1 x hx'] at g3
    exact g3

/-- **The Cauchy–Riemann section over `Y_D(ℝ × Q, γ̄)`** (Theorem 3.28), near an orbit `P = ([γ], T, k)` of a stable Hamiltonian structure, for a tube `(U, Φ)` and the weights `δ` of a
weight sequence.  On the open set `valQ U` of the maps of the disk pair with values in `ℝ × U`, the section `∂̄_J̃` of the strong bundle `𝓔 = ā^* X₀^{2,δ}` is sc-smooth, and its zeros are the
`J̃`-holomorphic curves.  At every smooth broken curve `(0, u₀)` in this set there are a strong bundle chart `C` of `𝓔` centred at `(0, u₀)`, over an open subset of `valQ U`, and a filled version
`g` of `∂̄_J̃` in `C`, whose zeros are the points of the chart whose curves are `J̃`-holomorphic.

The condition on the values is a condition on the size of the disks; for whole curves see `SFT.Building.EndLocalization`. -/
theorem cauchyRiemann_orbit (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hc : IsTube c) (hi : Injective (c.Φ ∘ γ.1)) (hn : n = finrank ℝ E)
    (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (w : WeightSequence J) (D : DiskPair) (hβ : IsCutoff β) :
    let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
    let h0 : 0 < δ 0 := (w.δ 0).pos _
    let hmono : StrictMono δ := w.strictMono _
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    IsOpen (valQ (D := D) (o := P.weighted h0 hmono) c.U) ∧
    (yqPolyfold D (P.weighted h0 hmono)).IsScSmoothOn (QBun P h0 hmono hβ x₀ y₀ n).toMPolyfold0 (dbarQ c h0 hmono J hβ x₀ y₀) (valQ c.U) ∧
    (∀ y : YQ D (P.weighted h0 hmono), y ∈ valQ c.U → (dbarQ c h0 hmono J hβ x₀ y₀ y = ptG y 0 ↔ IsHolQ J x₀ y₀ y)) ∧
    ∀ u₀ : ZQ D (P.weighted h0 hmono), YQ.node u₀ ∈ (yqPolyfold D (P.weighted h0 hmono)).smoothSet → YQ.node u₀ ∈ valQ c.U →
      ∃ (C : StrongBundleChart (yqPolyfold D (P.weighted h0 hmono)) (Gproj 2 δ h0.le hmono (Fin n) hβ (aDQ (o := P.weighted h0 hmono) x₀ y₀)))
        (h0U : (0 : C.φ.model.E 0) ∈ C.U) (g : C.φ.model.E 0 → C.F 0), (QBun P h0 hmono hβ x₀ y₀ n).IsChart C ∧ YQ.node u₀ ∈ C.φ.source ∧ C.φ (YQ.node u₀) = 0 ∧
        C.φ.source ⊆ valQ c.U ∧ IsFilledVersion C.relOpen C.isRetraction h0U (C.principal (dbarQ c h0 hmono J hβ x₀ y₀)) g ∧
        ∀ x ∈ C.U, g x = 0 ↔ x ∈ C.φ.model.O ∧ IsHolQ J x₀ y₀ (C.φ.symm x) := by
  intro δ h0 hmono x₀ y₀
  have hφ := chosenEmb_spec E Q
  have key : ∀ y ∈ valQ (D := D) (o := P.weighted h0 hmono) c.U, ∃ T : TubeData c (chosenEmb E Q), y ∈ valQ T.O := fun y hy => by
    obtain ⟨K, h1, h2, h3⟩ := exists_compact_valQ hφ c.isOpen (mem_weighted_cls hγ h0 hmono) c.mem hy
    obtain ⟨T, hT⟩ := exists_tubeData (continuous_coinduced_dom.2 γ.2.smooth.continuous) c hc hφ h1 h2
    exact ⟨T, valQ_mono hT h3⟩
  have hU := isOpen_valQ (D := D) (o := P.weighted h0 hmono) c.isOpen (mem_weighted_cls hγ h0 hmono) c.mem
  refine ⟨hU, IsScSmoothOn.of_locally hU fun y hy => ?_, fun y hy => ?_, fun u₀ hs hu => ?_⟩
  · obtain ⟨T, hT⟩ := key y hy
    have h1 := isScSmoothOn_dbarQ hγ c hi h0 hmono hφ T hβ x₀ y₀ hA hP hE
    exact ⟨_, h1.isOpen, hT, valQ_mono T.subset, h1⟩
  · obtain ⟨T, hT⟩ := key y hy
    exact dbarQ_eq_zero_iff hγ c hi h0 hmono hφ T hβ x₀ y₀ hn hA hP hE hT
  · obtain ⟨T, hT⟩ := key _ hu
    obtain ⟨p₀, h₀, -, -, hF, Ω, R, π, W, F, h, V, G, h0U, h1, h2, h3, h4, -, -, h5, h6⟩ := exists_dbarQChart hP hγ c hi hn hA hE w D hβ hφ T u₀ hs hT
    exact ⟨G.chart, h0U, _, h1, h2, h3, h4.trans (valQ_mono T.subset), h5, h6⟩

end Filled

open SFT.Ellipsoid in
/-- **The hypotheses hold at the orbits `z₂ = 0`, of every covering number, of an irrational ellipsoid.** -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ (b : ℝ) (hb : 1 ≤ b) (γ : EmbeddedLoop R3 S3)
    (c : OrbitChart R3 (γ.1 : S1 → S3) (Fin 3)) (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)),
    IsReebOrbit (ellSH hb) (circOrb hb k hk) ∧ γ ∈ (circOrb hb k hk).reps ∧ IsTube c ∧ Injective (c.Φ ∘ γ.1) ∧ ContDiff ℝ ∞ A ∧ c.Extends (ellCJ hb) A ∧
      Nonempty (WeightSequence (ellCJ hb)) ∧ HasProperEmbedding R3 S3 := by
  have hb : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hP := isReebOrbit_circle hb k hk
  have hγ : (⟨circ √2, isEmbeddedLoop_circ hb⟩ : EmbeddedLoop _ _) ∈ (circOrb hb k hk).reps := rfl
  obtain ⟨c, e, A, h4, h5, h6, h1, h2, h3⟩ := exists_injective_orbitChart (n := 3) le_rfl (ellCJ hb) hP hγ (by simp)
  exact ⟨√2, hb, _, c, A, hP, hγ, ⟨e, h4, h5, h6⟩, h1, h2, h3, exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb irrational_sqrt_two), inferInstance⟩

end SFT.Filler
