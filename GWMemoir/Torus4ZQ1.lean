import GWMemoir.Torus4GlobR4d
import GWMemoir.AtlasIndForm
import GWMemoir.LinearCRNodesDenseGeo

/-!
# The pull-back of `(0,1)`-forms through a diffeomorphism, read in the disc charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`W`), §2.6 (Theorem 2.55, p. 56) and §3.1 (p. 66), for the forms: the fibre part of the
reparametrizations by Möbius maps used in Lemma 3.17.

For a diffeomorphism `N` of `S` the pull-back of a form is `N^*ξ (y) = ξ(N y) ∘ dN_y`
(`zqPull`).  Read in the disc chart at `z` and the disc chart at `z'`, the derivative of `N` is
the derivative of the chart expression `zqG N z z' = φ_{z'} ∘ N ∘ φ_z⁻¹` (`zq_formAt_pull`), so
the representative of `N^*ξ` in the disc `i`, direction `d`, coordinate `k`, is

  `∑_{j, d'} a_{(i,d,k),(j,d',k)} · (v_{j,d',k} ∘ mtrans_{ij})`,

with `a = mCoef · (D(φ_{z_j} ∘ N ∘ φ_{z_i}⁻¹) e_d)_{d'}` (`zqCoef`, `zqA`): the coefficient of the
sections (`mCoef`, `GWMemoir.Torus4GlobR1`) times the entries of the Jacobian, the factor `Ψ′`
of the pull-back of forms.

* `zqPull`, `zqG`, **`zq_formAt_pull`**;
* `zqJac`, `zqCoef`, `zqA`, `tsupport_zqA`;
* **`zq_piece_sum`**: the pieces summed over the discs, the directions and the coordinates give
  the representative of `N^*ξ` (constant map `u`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The pull-back and its chart expression -/

section Pull

variable {m : ℕ} {X : NodalSurface m}

/-- **The pull-back of a form**: `N^*ξ (y) = ξ(N y) ∘ dN_y`. -/
def zqPull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) : Form E X :=
  fun y => (ξ (N y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y)

lemma zqPull_apply (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) (y : X.S)
    (v : E2) : zqPull N ξ y v = ξ (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y v) := rfl

/-- The chart expression `φ_{z'} ∘ N ∘ φ_z⁻¹` of a map of `S`. -/
def zqG (N : X.S → X.S) (z z' : X.S) : E2 → E2 :=
  fun w => extChartAt 𝓘(ℝ, E2) z' (N ((extChartAt 𝓘(ℝ, E2) z).symm w))

variable (hT : ChartsOnto X)

include hT in
/-- The derivative of the inverse of a chart is the change of tangent coordinates. -/
lemma zq_mfderiv_symm (z : X.S) (w v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm w v =
      tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm w)
        ((extChartAt 𝓘(ℝ, E2) z).symm w) v := by
  have hw : w ∈ (extChartAt 𝓘(ℝ, E2) z).target := by rw [hT z]; exact mem_univ _
  have hy : (extChartAt 𝓘(ℝ, E2) z).symm w ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    (extChartAt 𝓘(ℝ, E2) z).map_target hw
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm w := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (x := z) hw
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  have h1 := tcc_mfderivN hd z hy v
  have e : (fun w' => extChartAt 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm w')) = id := by
    funext w'
    exact (extChartAt 𝓘(ℝ, E2) z).right_inv (by rw [hT z]; exact mem_univ _)
  rw [e, fderiv_id, ContinuousLinearMap.id_apply] at h1
  have key : ∀ x : E2, tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm w)
      ((extChartAt 𝓘(ℝ, E2) z).symm w) (tangentCoordChange 𝓘(ℝ, E2)
        ((extChartAt 𝓘(ℝ, E2) z).symm w) z ((extChartAt 𝓘(ℝ, E2) z).symm w) x) = x := fun x => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm w)
    ((extChartAt 𝓘(ℝ, E2) z).symm w)) h1
  exact (key _).symm.trans h2

variable {q : Q}

include hT in
/-- **The pull-back read in two disc charts**: at `y = φ_z⁻¹ w` with `N y` in the chart at `z'`,
`N^*ξ` read in the chart at `z` is `ξ` read in the chart at `z'` composed with the derivative of
the chart expression `φ_{z'} ∘ N ∘ φ_z⁻¹` at `w`. -/
lemma zq_formAt_pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X)
    (z z' : X.S) (w : E2)
    (hw : N ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) z').source) (v : E2) :
    formAt (fun _ : X.S => q) z (zqPull N ξ) ((extChartAt 𝓘(ℝ, E2) z).symm w) v =
      formAt (fun _ : X.S => q) z' ξ (N ((extChartAt 𝓘(ℝ, E2) z).symm w))
        (fderiv ℝ (zqG N z z') w v) := by
  set y := (extChartAt 𝓘(ℝ, E2) z).symm w with hy
  have hwt : w ∈ (extChartAt 𝓘(ℝ, E2) z).target := by rw [hT z]; exact mem_univ _
  have hds : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm w := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (x := z) hwt
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  have hN : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y :=
    N.contMDiff.mdifferentiableAt (by simp)
  have hτ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => N ((extChartAt 𝓘(ℝ, E2) z).symm w))
      w := hN.comp w hds
  have h1 := form_mfderiv (q := q) ξ hτ z' hw v
  have hc : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => N ((extChartAt 𝓘(ℝ, E2) z).symm w)) w v =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y
        (tangentCoordChange 𝓘(ℝ, E2) z y y v) := by
    have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N ∘ (extChartAt 𝓘(ℝ, E2) z).symm) w =
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm w) :=
      mfderiv_comp w hN hds
    rw [show (fun w => N ((extChartAt 𝓘(ℝ, E2) z).symm w)) =
      N ∘ (extChartAt 𝓘(ℝ, E2) z).symm from rfl, e]
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y) (zq_mfderiv_symm hT z w v)
  rw [hc] at h1
  rw [formAt_of_const (q := q) (fun _ => rfl), ContinuousLinearMap.comp_apply, zqPull_apply]
  exact h1

end Pull

/-! ## 2. The coefficients -/

section Coef

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)

variable (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞)

/-- The entry `(d, d')` of the Jacobian of `φ_{z'} ∘ N ∘ φ_z⁻¹` at the point of the strip. -/
def zqJac (z : X.S) (ε : ℝ) (z' : X.S) (d d' : Fin 2) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ (zqG N z z') (X.place z ε p) (EuclideanSpace.single d 1)) d'

/-- **The coefficient of the piece `(d, d')` through `N`**: `mCoef` times the Jacobian entry. -/
def zqCoef (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (d d' : Fin 2) (p : ℝ × ℝ) :
    ℝ :=
  mCoef N ρ z ε z' ε' p * zqJac N z ε z' d d' p

/-- The coefficients of the pull-back on the fibre blocks: `zqCoef` on the diagonal of the
coordinates of `E`. -/
def zqA {u : X.S → Q} (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → X.S → ℝ) (o t : Ix A) :
    ℝ × ℝ → ℝ :=
  if o.2.2 = t.2.2 then
    zqCoef N (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) o.2.1 t.2.1
  else 0

include hT in
lemma tsupport_zqCoef_sub (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (d d' : Fin 2) :
    tsupport (zqCoef N ρ z ε z' ε' d d') ⊆ pieceK (ρ ∘ N) z ε :=
  (tsupport_mul_subset_left).trans (tsupport_mCoef_sub hT ρ z ε z' ε')

include hT in
lemma tsupport_zqA {u : X.S → Q} (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → X.S → ℝ)
    (o t : Ix A) : tsupport (zqA N A ρ o t) ⊆ pieceK (ρ t.1 ∘ N) (A.center o.1) (A.ε o.1) := by
  unfold zqA
  split_ifs
  · exact tsupport_zqCoef_sub hT N _ _ _ _ _ _ _
  · simp

end Coef

/-! ## 3. The pieces summed: the representative of `N^*ξ` -/

section Piece

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q} {u : X.S → Q}
  (hu : ∀ x, u x = q) {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  {A : SectionAtlas (E := E) X u}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))

include hT hu hρ in
/-- One disc `j`: the pieces summed over the directions `d'`. -/
lemma zq_piece_disc (i j : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E X) (p : ℝ × ℝ) :
    ∑ d' : Fin 2, zqCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) d d' p *
        formDiscRep A j d' k ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
      discCut p * ρ j (N (X.discPt (A.center i) (A.ε i) p)) *
        crd k (formAt u (A.center i) (zqPull N ξ) (X.discPt (A.center i) (A.ε i) p)
          (EuclideanSpace.single d 1)) := by
  obtain rfl : u = fun _ => q := funext hu
  set y := X.discPt (A.center i) (A.ε i) p with hy
  by_cases hp : p ∈ pieceK ((ρ j : X.S → ℝ) ∘ N) (A.center i) (A.ε i)
  · have hpD := pieceK_sub_mPieceDom (hρ j) hp
    have hdom := (mPieceDom_sub hpD).1
    have hne := (discCut_pos (mPieceDom_sub hpD).2).ne'
    have hNy : X.discPt (A.center j) (A.ε j)
        (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) = N y :=
      discPt_mtrans (A.ε_pos j).ne' hdom
    have hw : N ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm (X.place (A.center i) (A.ε i) p)) ∈
        (extChartAt 𝓘(ℝ, E2) (A.center j)).source := hdom
    set w := fderiv ℝ (zqG N (A.center i) (A.center j)) (X.place (A.center i) (A.ε i) p)
      (EuclideanSpace.single d 1) with hwdef
    set L : E2 →L[ℝ] E := formAt (fun _ : X.S => q) (A.center j) ξ (N y) with hL
    have e1 : ∀ d' : Fin 2, zqCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) d d' p *
        formDiscRep A j d' k ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
        discCut p * ρ j (N y) * (w d' * crd k (L (EuclideanSpace.single d' 1))) := by
      intro d'
      simp only [zqCoef, zqJac, mCoef, formDiscRep, hNy, hL, hwdef]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun d' _ => e1 d', ← Finset.mul_sum]
    have e3 := sum_fin2_coord w ((crd k).toContinuousLinearMap.comp L)
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] at e3
    rw [e3, hL, hwdef]
    have e4 := zq_formAt_pull (q := q) hT N ξ (A.center i) (A.center j)
      (X.place (A.center i) (A.ε i) p) hw (EuclideanSpace.single d 1)
    change _ = discCut p * ρ j (N y) * crd k (formAt (fun _ : X.S => q) (A.center i) (zqPull N ξ)
      ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm (X.place (A.center i) (A.ε i) p))
        (EuclideanSpace.single d 1))
    rw [e4]
    rfl
  · have h0 : ∀ d' : Fin 2, zqCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) d d' p = 0 :=
      fun d' => image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_zqCoef_sub hT N _ _ _ _ _
        _ _ h)
    simp only [h0, zero_mul, Finset.sum_const_zero]
    have h1 : discCut p * ((ρ j : X.S → ℝ) ∘ N) y = 0 := piece_zero hp
    simp only [comp_apply] at h1
    rw [h1, zero_mul]

include hT hu hρ in
/-- **The pieces summed over the discs, directions and coordinates give the representative of
`N^*ξ`** (constant map). -/
lemma zq_piece_sum (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (ξ : Form E X)
    (p : ℝ × ℝ) :
    ∑ t : Ix A, zqA N A (fun j => ρ j) (i, d, k) t p *
        formDiscRep A t.1 t.2.1 t.2.2 ξ (mtrans N (A.center i) (A.ε i) (A.center t.1) (A.ε t.1) p) =
      formDiscRep A i d k (zqPull N ξ) p := by
  set y := X.discPt (A.center i) (A.ε i) p with hy
  rw [Fintype.sum_prod_type]
  have hj : ∀ j : Fin A.nd, ∑ s : Fin 2 × Fin (Module.finrank ℝ E),
      zqA N A (fun j => ρ j) (i, d, k) (j, s) p *
        formDiscRep A j s.1 s.2 ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
      discCut p * ρ j (N y) *
        crd k (formAt u (A.center i) (zqPull N ξ) y (EuclideanSpace.single d 1)) := by
    intro j
    rw [Fintype.sum_prod_type]
    have e : ∀ d' : Fin 2, ∑ l : Fin (Module.finrank ℝ E),
        zqA N A (fun j => ρ j) (i, d, k) (j, d', l) p *
          formDiscRep A j d' l ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
        zqCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) d d' p *
          formDiscRep A j d' k ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) := by
      intro d'
      have e' : ∀ l : Fin (Module.finrank ℝ E), zqA N A (fun j => ρ j) (i, d, k) (j, d', l) p *
          formDiscRep A j d' l ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
          if k = l then zqCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) d d' p *
            formDiscRep A j d' k ξ (mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p)
          else 0 := by
        intro l
        by_cases h : k = l
        · subst h; simp [zqA]
        · simp [zqA, h]
      rw [Finset.sum_congr rfl fun l _ => e' l, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun d' _ => e d']
    exact zq_piece_disc hT hu hρ i j d k ξ p
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_mul, ← Finset.mul_sum]
  have h := ρ.sum_eq_one (x := N y) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, mul_one]
  rfl

end Piece

end GWMemoir
