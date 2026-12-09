import GWMemoir.AtlasIndSec
import GWMemoir.LinearCRKernel

/-!
# The change of disc charts through a diffeomorphism of the surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(p. 66), for the relabellings of `GWMemoir.Torus4GlobS2`: composition with a diffeomorphism `N`
of the surface is an sc-isomorphism of `H^{3,δ₀}_c(S, u*TQ)` at a constant map `u`.

For one atlas `A` and a diffeomorphism `N` of `S` (charts onto `ℝ²`, no nodes), the transitions
from the disc `(z, ε)` to the disc `(z', ε')` through `N` are `mtrans N z ε z' ε' p =
stripPt z' ε' (N (discPt z ε p))`; with a partition of unity `ρ_j` subordinate to the discs, the
representative of `η ∘ N` in the disc `i` is `∑_j a_{ij} · (v_j ∘ mtrans_{ij})`, with
`a_{ij} = discCut · (ρ_j ∘ N ∘ discPt_i) / (discCut ∘ mtrans_{ij})` (`mCoef`).  This is the
operator `tOp` of `GWMemoir.AtlasIndSec` with these coefficients and transitions.

* `mtrans`, `mtDom`, `contDiffOn_mtrans`, `mtrans_mtrans` (the inverse is the transition
  through `N⁻¹`), `det_mtrans_ne`, **`exists_mChartChange`**: one piece is a `ChartChange`.
* `mCoef`, `contDiff_mCoef`, `tsupport_mCoef_sub`.
* **`tOp_isRep_comp`**: the operator maps the representatives of `η` to those of `η ∘ N`.
* **`exists_secTransferComp`**, **`exists_secIsoComp`**: an sc-operator of the blocks, and an
  sc-isomorphism of the section space, mapping the representatives of `η` to those of `η ∘ N`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Transitions through a diffeomorphism -/

section Transition

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞)

/-- The transition from the strip of `(z, ε)` to the strip of `(z', ε')` through `N`. -/
def mtrans (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  stripPt z' ε' (N (X.discPt z ε p))

/-- Its domain: the points whose image under `N` lies in the chart at `z'`. -/
def mtDom (z : X.S) (ε : ℝ) (z' : X.S) : Set (ℝ × ℝ) :=
  {p | N (X.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) z').source}

variable {N}

include hT in
lemma isOpen_mtDom (z : X.S) (ε : ℝ) (z' : X.S) : IsOpen (mtDom N z ε z') :=
  (isOpen_extChartAt_source z').preimage (N.continuous.comp (continuous_discPt hT z ε))

include hT in
lemma contDiffOn_mtrans (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    ContDiffOn ℝ ∞ (mtrans N z ε z' ε') (mtDom N z ε z') := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ fun p => N (X.discPt z ε p) :=
    N.contMDiff.comp (contMDiff_discPt hT z ε)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞
      (fun p => extChartAt 𝓘(ℝ, E2) z' (N (X.discPt z ε p))) (mtDom N z ε z') :=
    (contMDiffOn_extChartAt (x := z')).comp h1.contMDiffOn fun p hp => by
      rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp
  exact (contDiff_placeInv z' ε').comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h2)

lemma discPt_mtrans {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε' : ε' ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ mtDom N z ε z') : X.discPt z' ε' (mtrans N z ε z' ε' p) = N (X.discPt z ε p) :=
  discPt_stripPt hε' hp

include hT in
lemma mtrans_mtrans {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ mtDom N z ε z') :
    mtrans N.symm z' ε' z ε (mtrans N z ε z' ε' p) = p := by
  rw [mtrans, discPt_mtrans hε' hp, N.symm_apply_apply, stripPt, extChartAt_discPt hT,
    placeInv_place z hε]

include hT in
lemma mtrans_mem {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε' : ε' ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ mtDom N z ε z') : mtrans N z ε z' ε' p ∈ mtDom N.symm z' ε' z := by
  change N.symm (X.discPt z' ε' (mtrans N z ε z' ε' p)) ∈ (extChartAt 𝓘(ℝ, E2) z).source
  rw [discPt_mtrans hε' hp, N.symm_apply_apply]
  exact discPt_mem_source hT z ε p

include hT in
lemma injOn_mtrans {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0) :
    InjOn (mtrans N z ε z' ε') (mtDom N z ε z') := fun p hp p' hp' h => by
  rw [← mtrans_mtrans hT hε hε' hp, ← mtrans_mtrans hT hε hε' hp', h]

include hT in
/-- The derivative of a transition through `N` is invertible. -/
lemma det_mtrans_ne {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ mtDom N z ε z') : (fderiv ℝ (mtrans N z ε z' ε') p).det ≠ 0 := by
  have hd1 : DifferentiableAt ℝ (mtrans N z ε z' ε') p :=
    ((contDiffOn_mtrans hT z ε z' ε').contDiffAt
      ((isOpen_mtDom hT z ε z').mem_nhds hp)).differentiableAt (by simp)
  have hq := mtrans_mem hT hε' hp
  have hd2 : DifferentiableAt ℝ (mtrans N.symm z' ε' z ε) (mtrans N z ε z' ε' p) :=
    ((contDiffOn_mtrans hT z' ε' z ε).contDiffAt
      ((isOpen_mtDom hT z' ε' z).mem_nhds hq)).differentiableAt (by simp)
  have hev : (mtrans N.symm z' ε' z ε ∘ mtrans N z ε z' ε') =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_mtDom hT z ε z').mem_nhds hp] with p' hp'
    exact mtrans_mtrans hT hε hε' hp'
  have hc := fderiv_comp p hd2 hd1
  rw [hev.fderiv_eq, fderiv_id] at hc
  set M := fderiv ℝ (mtrans N.symm z' ε' z ε) (mtrans N z ε z' ε' p)
  set L := fderiv ℝ (mtrans N z ε z' ε') p
  have h1 : LinearMap.det ((M : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ∘ₗ (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) = 1 := by
    have e : ((M : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ∘ₗ (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) = LinearMap.id :=
      LinearMap.ext fun v => (congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => T v) hc).symm
    rw [e, LinearMap.det_id]
  rw [LinearMap.det_comp] at h1
  intro h0
  change LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = 0 at h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

end Transition

/-! ## 2. The pieces -/

section Piece

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}

variable (N) in
/-- The open set of the strip of `(z, ε)` mapped by `N` into the disc of `(z', ε')`. -/
def mPieceDom (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) : Set (ℝ × ℝ) :=
  (fun p => N (X.discPt z ε p)) ⁻¹' discSet z' ε'

include hT in
lemma isOpen_mPieceDom (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    IsOpen (mPieceDom N z ε z' ε') :=
  (isOpen_discSet z' ε').preimage (N.continuous.comp (continuous_discPt hT z ε))

lemma mPieceDom_sub {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ mPieceDom N z ε z' ε') : p ∈ mtDom N z ε z' ∧ mtrans N z ε z' ε' p ∈ discD := hp

lemma tsupport_comp_N (ρ : X.S → ℝ) : tsupport (ρ ∘ N) = N ⁻¹' tsupport ρ :=
  tsupport_comp_eq_preimage ρ N.toHomeomorph

lemma pieceK_sub_mPieceDom {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ}
    (hρ : tsupport ρ ⊆ discSet z' ε') : pieceK (ρ ∘ N) z ε ⊆ mPieceDom N z ε z' ε' :=
  fun p hp => hρ (by have := hp.2; rwa [mem_preimage, tsupport_comp_N] at this)

variable (N) in
/-- The coefficient `discCut · (ρ ∘ N ∘ discPt) / (discCut ∘ mtrans)`. -/
def mCoef (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (p : ℝ × ℝ) : ℝ :=
  discCut p * ρ (N (X.discPt z ε p)) / discCut (mtrans N z ε z' ε' p)

include hT in
lemma tsupport_mCoef_sub (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    tsupport (mCoef N ρ z ε z' ε') ⊆ pieceK (ρ ∘ N) z ε :=
  closure_minimal (fun p hp => by_contra fun h => hp (by
      rw [mCoef, show discCut p * ρ (N (X.discPt z ε p)) = 0 from piece_zero h, zero_div]))
    (isCompact_pieceK hT _ z ε).isClosed

include hT in
lemma contDiff_mCoef (ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ)
    (hρ : tsupport ρ ⊆ discSet z' ε') : ContDiff ℝ ∞ (mCoef N ρ z ε z' ε') := by
  set V := mPieceDom N z ε z' ε'
  have hVo : IsOpen V := isOpen_mPieceDom hT z ε z' ε'
  have hNd : Continuous fun p => N (X.discPt z ε p) := N.continuous.comp (continuous_discPt hT z ε)
  have hW : IsOpen ((fun p => N (X.discPt z ε p)) ⁻¹' tsupport ρ)ᶜ :=
    ((isClosed_tsupport ρ).preimage hNd).isOpen_compl
  refine contDiff_of_open_cover hVo hW (fun p => ?_) ?_ ?_
  · by_cases h : N (X.discPt z ε p) ∈ tsupport ρ
    · exact Or.inl (hρ h)
    · exact Or.inr h
  · have hdt : ContDiffOn ℝ ∞ (mtrans N z ε z' ε') V :=
      (contDiffOn_mtrans hT z ε z' ε').mono fun p hp => (mPieceDom_sub hp).1
    have hcut : ContDiffOn ℝ ∞ (fun p => discCut (mtrans N z ε z' ε' p)) V :=
      contDiff_discCut.comp_contDiffOn hdt
    have hne : ∀ p ∈ V, discCut (mtrans N z ε z' ε' p) ≠ 0 := fun p hp =>
      (discCut_pos (mPieceDom_sub hp).2).ne'
    have hρN : ContDiff ℝ ∞ fun p => ρ (N (X.discPt z ε p)) :=
      contMDiff_iff_contDiff.1 (ρ.contMDiff.comp (N.contMDiff.comp (contMDiff_discPt hT z ε)))
    exact (contDiff_discCut.contDiffOn.mul hρN.contDiffOn).div hcut hne
  · intro p hp
    simp [mCoef, image_eq_zero_of_notMem_tsupport hp]

include hT in
/-- **A piece of the change of disc charts through `N` is a `ChartChange`**: `mtrans` agrees on
`pieceK` with a globally smooth map. -/
theorem exists_mChartChange {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0)
    (hε' : ε' ≠ 0) (hρ : tsupport ρ ⊆ discSet z' ε') :
    ∃ D : ChartChange, D.K = pieceK (ρ ∘ N) z ε ∧
      ∀ p ∈ D.K, D.ψ p = mtrans N z ε z' ε' p := by
  set V := mPieceDom N z ε z' ε'
  set K := pieceK (ρ ∘ N) z ε
  have hVo : IsOpen V := isOpen_mPieceDom hT z ε z' ε'
  have hKc : IsCompact K := isCompact_pieceK hT _ z ε
  have hKV : K ⊆ V := pieceK_sub_mPieceDom hρ
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × ℝ) (n := ⊤)
    hVo.isClosed_compl hKc.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  obtain ⟨O, hOo, hVO, hO⟩ := eventually_nhdsSet_iff_exists.1 h0
  obtain ⟨O', hO'o, hKO', hO'⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hχ : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => χ p • mtrans N z ε z' ε' p
  have hψ : ContDiff ℝ ∞ ψ := by
    refine contDiff_of_open_cover hVo hOo (fun p => ?_) ?_ fun p hp => by simp [ψ, hO p hp]
    · by_cases h : p ∈ V
      · exact Or.inl h
      · exact Or.inr (hVO h)
    · exact hχ.contDiffOn.smul
        ((contDiffOn_mtrans hT z ε z' ε').mono fun p hp => (mPieceDom_sub hp).1)
  have hψeq : ∀ p ∈ O', ψ p = mtrans N z ε z' ε' p := fun p hp => by simp [ψ, hO' p hp]
  have hev : ∀ p ∈ K, ψ =ᶠ[𝓝 p] mtrans N z ε z' ε' := fun p hp => by
    filter_upwards [hO'o.mem_nhds (hKO' hp)] with p' hp' using hψeq p' hp'
  refine ⟨{
    K := K
    ψ := ψ
    isCompact := hKc
    sub := fun p hp => closedDisc_sub hp.1
    smooth := hψ
    injOn := fun p hp p' hp' h => by
      rw [hψeq p (hKO' hp), hψeq p' (hKO' hp')] at h
      exact injOn_mtrans hT hε hε' (mPieceDom_sub (hKV hp)).1 (mPieceDom_sub (hKV hp')).1 h
    det_ne := fun p hp => by
      rw [(hev p hp).fderiv_eq]
      exact det_mtrans_ne hT hε hε' (mPieceDom_sub (hKV hp)).1
    mapsTo := fun p hp => by
      rw [hψeq p (hKO' hp)]
      exact discD_sub (mPieceDom_sub (hKV hp)).2 }, rfl, fun p hp => hψeq p (hKO' hp)⟩

end Piece

/-! ## 3. The operator on the blocks -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q} {u : X.S → Q}
  (hu : ∀ x, u x = q) {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}

include hu in
/-- At a constant map the disc representative is `discCut · e_k*(η ∘ discPt)`. -/
lemma discRep_of_const (A : SectionAtlas (E := E) X u) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) (η : Section E X) (p : ℝ × ℝ) :
    discRep A i k η p = discCut p * crd k (η (X.discPt (A.center i) (A.ε i) p)) := by
  simp only [discRep, hu]
  rw [tangentCoordChange_self (mem_extChartAt_source q)]

variable (N) in
/-- The coefficients of the change through `N`: `mCoef` on the diagonal of the coordinates. -/
def aComp (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → X.S → ℝ) (o t : SIx A) :
    ℝ × ℝ → ℝ :=
  if o.2 = t.2 then mCoef N (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) else 0

include hT in
lemma contDiff_aComp (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j)) (o t : SIx A) :
    ContDiff ℝ ∞ (aComp N A (fun j => ρ j) o t) := by
  unfold aComp
  split_ifs
  · exact contDiff_mCoef hT (ρ t.1) _ _ _ _ (hρ t.1)
  · exact contDiff_const

include hT in
lemma tsupport_aComp (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → X.S → ℝ) (o t : SIx A) :
    tsupport (aComp N A ρ o t) ⊆ pieceK (ρ t.1 ∘ N) (A.center o.1) (A.ε o.1) := by
  unfold aComp
  split_ifs
  · exact tsupport_mCoef_sub hT _ _ _ _ _
  · simp

variable {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))
  {D : Fin A.nd → Fin A.nd → ChartChange}
  (hDK : ∀ i j, (D i j).K = pieceK ((ρ j : X.S → ℝ) ∘ N) (A.center i) (A.ε i))
  (hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = mtrans N (A.center i) (A.ε i) (A.center j) (A.ε j) p)
  (hc : ∀ o t, ContDiff ℝ ∞ (aComp N A (fun j => ρ j) o t))
  (hs : ∀ o t, tsupport (aComp N A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K)

include hT hu hρ hDK hDψ in
/-- The pieces summed over the discs: the representative of `η ∘ N`. -/
lemma comp_piece_sum (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    ∑ t : SIx A, aComp N A (fun j => ρ j) (i, k) t p * discRep A t.1 t.2 η ((D i t.1).ψ p) =
      discRep A i k (η ∘ N) p := by
  set d := X.discPt (A.center i) (A.ε i) p with hd
  rw [Fintype.sum_prod_type]
  have hj : ∀ j : Fin A.nd, ∑ l, aComp N A (fun j => ρ j) (i, k) (j, l) p *
      discRep A j l η ((D i j).ψ p) = discCut p * ρ j (N d) * crd k (η (N d)) := by
    intro j
    have e : ∀ l, aComp N A (fun j => ρ j) (i, k) (j, l) p * discRep A j l η ((D i j).ψ p) =
        if k = l then mCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p *
          discRep A j k η ((D i j).ψ p) else 0 := by
      intro l
      by_cases h : k = l
      · subst h; simp [aComp]
      · simp [aComp, h]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    by_cases hp : p ∈ pieceK ((ρ j : X.S → ℝ) ∘ N) (A.center i) (A.ε i)
    · have hpD := pieceK_sub_mPieceDom (hρ j) hp
      have hne := (discCut_pos (mPieceDom_sub hpD).2).ne'
      rw [hDψ i j p ((hDK i j) ▸ hp), discRep_of_const hu,
        discPt_mtrans (A.ε_pos j).ne' (mPieceDom_sub hpD).1, mCoef]
      field_simp
      rw [hd]
    · have h0 : mCoef N (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_mCoef_sub hT _ _ _ _ _ h)
      have h1 : discCut p * ρ j (N d) = 0 := piece_zero hp
      rw [h0, zero_mul, h1, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_mul, ← Finset.mul_sum]
  have h := ρ.sum_eq_one (x := N d) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, mul_one, discRep_of_const hu]
  rfl

include hT hu hρ hDK hDψ in
/-- **The operator maps the representatives of `η` to the representatives of `η ∘ N`.** -/
theorem tOp_isRep_comp (hnn : IsEmpty (Fin A.nn)) {η : Section E X}
    {v : (blocks A δ h0 hmono) 0} (hv : IsRep η v) :
    IsRep (A := A) (η ∘ N) (tOp δ h0 hmono D (aComp N A fun j => ρ j) hc hs 0 v) := by
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx A, aComp N A (fun j => ρ j) (i, k) t x *
      H.val (v.1 t) ((D i t.1).ψ x) =
        aComp N A (fun j => ρ j) (i, k) t x * discRep A t.1 t.2 η ((D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (hs (i, k) t) (hv.1 t.1 t.2)
  filter_upwards [coeFn_tOp D _ hc hs v (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  exact comp_piece_sum hT hu hρ hDK hDψ i k η x

end Rep

/-! ## 4. The sc-isomorphism of the section space -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)

include hX hT hu in
/-- **The change of disc charts through `N`** (constant `u`, no nodes, charts onto `ℝ²`): an
sc-operator of the blocks mapping the representatives of each `η` to those of `η ∘ N`. -/
theorem exists_secTransferComp (A : SectionAtlas (E := E) X u)
    (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ T : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono),
      ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
        IsRep (A := A) (η ∘ N) (T 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_mChartChange hT (N := N) (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne'
      (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aComp N A (fun j => ρ j) o t) :=
    fun o t => contDiff_aComp hT A (fun j => ρ j) hρ' o t
  have hs : ∀ o t, tsupport (aComp N A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aComp hT A (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hnn := isEmpty_neck_of_nodes_empty hX A
  refine ⟨tSc δ h0 hmono D _ hc hs hnn, fun η v hv => ?_⟩
  rw [tSc_zero]
  exact tOp_isRep_comp hT hu hρ' hDK hDψ hc hs hnn hv

variable {hX hT hu}
variable {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}

include hX hu in
/-- A transfer through `N` maps `sectionSpace A` into itself. -/
lemma transferComp_mem {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {T : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono)}
    (hT' : ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
      IsRep (A := A) (η ∘ N) (T 0 v)) :
    ∀ v ∈ sectionSpace A δ h0 hmono, T 0 v ∈ sectionSpace A δ h0 hmono := by
  have h0' : ∀ v ∈ sectionsSub A δ h0 hmono, T 0 v ∈ sectionsSub A δ h0 hmono := by
    rintro v ⟨η, hc, -, hr⟩
    refine ⟨η ∘ N, isContSection_of_const hu
      ((continuous_of_isContSection hu hc).comp N.continuous), fun x y hxy => ?_, hT' η v hr⟩
    rw [hX] at hxy; exact absurd hxy (notMem_empty _)
  intro v hv
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := T 0 '' (sectionsSub A δ h0 hmono : Set _))
    (t := (sectionSpace A δ h0 hmono : Set _))
    (by rintro _ ⟨w, hw, rfl⟩; exact Submodule.le_topologicalClosure _ (h0' w hw))
    (isClosed_sectionSpace A δ h0 hmono)
    (image_closure_subset_closure_image (T 0).continuous ⟨v, hv', rfl⟩)

/-- The transfers through `N` and `N⁻¹` are inverse on `sectionSpace`. -/
lemma transferComp_inv {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {T S : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono)}
    (hT' : ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
      IsRep (A := A) (η ∘ N) (T 0 v))
    (hS' : ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
      IsRep (A := A) (η ∘ N.symm) (S 0 v)) :
    ∀ v ∈ sectionSpace A δ h0 hmono, S 0 (T 0 v) = v := by
  intro v hv
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine (show EqOn (fun w => S 0 (T 0 w)) id (sectionsSub A δ h0 hmono : Set _) from ?_).closure
    ((S 0).continuous.comp (T 0).continuous) continuous_id hv'
  rintro w ⟨η, -, -, hr⟩
  have e : (η ∘ N) ∘ N.symm = η := funext fun y => congrArg η (N.apply_symm_apply y)
  have h2 := hS' _ _ (hT' η w hr)
  rw [e] at h2
  exact secRep_unique h2 hr

variable (hX hT hu)

include hX hT hu in
/-- **Composition with a diffeomorphism `N` is an sc-isomorphism of `H^{3,δ₀}_c(S, u*TQ)`** at a
constant map (no nodes, charts onto `ℝ²`): it maps the representatives of each `η` to those of
`η ∘ N`, and its inverse maps them to those of `η ∘ N⁻¹`. -/
theorem exists_secIsoComp (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hd : SectionsDense A δ h0 hmono)
    (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) :
    ∃ I : ScIso (sectionSc A δ h0 hmono hd) (sectionSc A δ h0 hmono hd),
      (∀ (η : Section E X) (v : (sectionSc A δ h0 hmono hd) 0), IsRep η v.1 →
        IsRep (A := A) (η ∘ N) (I 0 v).1) ∧
      ∀ (η : Section E X) (v : (sectionSc A δ h0 hmono hd) 0), IsRep η v.1 →
        IsRep (A := A) (η ∘ N.symm) ((I 0).symm v).1 := by
  obtain ⟨T, hT'⟩ := exists_secTransferComp hX hT hu A N δ h0 hmono
  obtain ⟨S, hS'⟩ := exists_secTransferComp hX hT hu A N.symm δ h0 hmono
  have hT'' : ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
      IsRep (A := A) (η ∘ N.symm.symm) (T 0 v) := fun η v hv => hT' η v hv
  refine ⟨ScIso.ofInverse _ _ T S (transferComp_mem (hX := hX) (hu := hu) hT')
    (transferComp_mem (hX := hX) (hu := hu) hS')
    (transferComp_inv hT' hS') (transferComp_inv (N := N.symm) hS' hT''),
    fun η v hv => hT' η v.1 hv, fun η v hv => ?_⟩
  exact hS' η v.1 hv

end Main

end GWMemoir
