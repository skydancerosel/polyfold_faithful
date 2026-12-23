import GWMemoir.P1Kk5
import GWMemoir.GwIsoFormDenseRep
import GWMemoir.NTTreeFD

/-!
# The fibres of the forms over two tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §2.4 (p. 51):
the space of the `(0,1)`-forms of class `(2, δ₀)` along the centre `c` of a tree of round spheres,
with its levels, does not depend on the atlas in which it is written.

Let `C`, `C₀` be two charts on the same tree `T` at the same centre `c`, with the same neck
parameters.  A form `ξ` along `c.fold` is `κ ξ + χ₃ Γ (χ₄ Γ⁻¹ ξ)` (`nt_decomp_form`).

* `p1kk6_exists_disc`: for two atlases along the same map and a function `θ` with support in the
  discs of the first one, an sc-operator which maps the representatives of `ξ` to the disc
  representatives of `θ ξ`;
* `p1kkNk`: the bijection between the necks of the two atlases;
* **`p1kk6_exists_const`**: the change of atlas for the forms anti-linear along the constant map;
* **`p1kk_exists_forms`**: an sc-operator between the blocks which maps the representatives of an
  anti-linear form along `c.fold` in `C` to its representatives in `C₀`;
* **`p1kk_exists_fib`**: the resulting sc-operator `ntFib C → ntFib C₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The change of atlas on the discs -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A B : SectionAtlas (E := E) X u}

/-- **The change of atlas `ξ ↦ θ ξ` on the discs**, for a smooth function `θ` with support in the
discs of `B`. -/
theorem p1kk6_exists_disc (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hA : DiscsInCharts A) {θ : X.S → ℝ} (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ θ)
    (hs : tsupport θ ⊆ ⋃ i, discSet (B.center i) (B.ε i)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ K : ScOperator (fibreBlocks B δ h0 hmono) (fibreBlocks A δ h0 hmono),
      ∀ (ξ : Form E X) (v : (fibreBlocks B δ h0 hmono) 0), IsFormRep ξ v →
        (∀ i d k, (H.val (fDiscBlock (K 0 v) i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          formDiscRep A i d k fun y => θ y • ξ y) ∧
        ∀ j k, fNeckBlock (K 0 v) j k = 0 := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_tsupport θ)
    (fun j : Fin B.nd => discSet (B.center j) (B.ε j)) (fun j => isOpen_discSet _ _) hs
  set ρf : Fin B.nd → X.S → ℝ := fun j x => θ x * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j => hθ.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (B.center j) (B.ε j) := fun j =>
    (tsupport_mul_subset_right).trans (hρ j)
  have hsum : ∀ x, ∑ j, ρf j x = θ x := fun x => by
    simp only [hρfdef]
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ tsupport θ
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  choose D hDK hDψ using fun (i : Fin A.nd) (j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρf j) (z := A.center i) (A.ε_pos i).ne' (B.ε_pos j).ne' (hρf j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aForm A B ρf o t) := fun o t =>
    contDiff_aForm hT hu hA (fun j => ⟨ρf j, hsm j⟩) hρf o t
  have hs' : ∀ o t, tsupport (aForm A B ρf o t) ⊆ (D o.1 t.1).K := fun o t =>
    (tsupport_aForm hT ρf o t).trans (hDK o.1 t.1).symm.subset
  refine ⟨⟨fun n => fTOp δ h0 hmono D (aForm A B ρf) hc hs' n, fun n v => ?_⟩,
    fun ξ v hv => ⟨fun i d k => ?_, fun j k => rfl⟩⟩
  · apply (fibreBlocks A δ h0 hmono).toBase_injective n
    rw [← ScScale.toBase_succ, p1ncg_toBase_fTOp, p1ncg_toBase_fTOp, ScScale.toBase_succ]
  · have h1 : ∀ᵐ x ∂cyl, ∀ t : Ix B, aForm A B ρf (i, d, k) t x *
        H.val (v.1 t) ((D i t.1).ψ x) = aForm A B ρf (i, d, k) t x *
          formDiscRep B t.1 t.2.1 t.2.2 ξ ((D i t.1).ψ x) :=
      ae_all_iff.2 fun t =>
        ChartChange.comp_congr (hs' (i, d, k) t) (hv.1 t.1 t.2.1 t.2.2)
    filter_upwards [coeFn_fTOp D _ hc hs' v (i, d, k), h1] with x hx1 hx2
    refine hx1.trans ?_
    simp only [hx2]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun j _ =>
        fpiece_eq (ρ := ρf) hT (hρf j) (hDK i j) (hDψ i j) d k ξ x,
      ← Finset.sum_mul, hsum]
    exact (p1ncg_formDiscRep_smul θ ξ i d k x).symm

end Disc

/-! ## 2. The necks of two atlases -/

section Neck

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C C₀ : NTChart T c)

/-- **The bijection between the necks of two charts** at the same nodal points. -/
theorem p1kk6_exists_nk : ∃ e : Fin C₀.A.nn ≃ Fin C.A.nn, ∀ j, C.A.node (e j) = C₀.A.node j := by
  choose e he using fun j => ntNeck_exists C.A (C₀.node_nodal j)
  choose f hf using fun j => ntNeck_exists C₀.A (C.node_nodal j)
  exact ⟨⟨e, f, fun j => ntNode_injective C₀.A C₀.hG ((hf _).trans (he j)),
    fun j => ntNode_injective C.A C.hG ((he _).trans (hf j))⟩, he⟩

/-- The bijection between the necks. -/
def p1kkNk : Fin C₀.A.nn ≃ Fin C.A.nn := (p1kk6_exists_nk C C₀).choose

lemma p1kkNk_node (j : Fin C₀.A.nn) : C.A.node (p1kkNk C C₀ j) = C₀.A.node j :=
  (p1kk6_exists_nk C C₀).choose_spec j

lemma p1kkNk_hol (j : Fin C₀.A.nn) : C.A.hol (p1kkNk C C₀ j) = C₀.A.hol j := by
  rw [C.hA, C₀.hA, p1kkNk_node]

variable {C C₀} (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1)

include h1 h1' in
/-- The neck representatives of the two atlases of the constant map are the same. -/
lemma p1kk6_neckRep (j : Fin C₀.A.nn) (k : Fin (Module.finrank ℝ E2)) (ξ : Form E2 T.X) :
    formNeckRep C.A (p1kkNk C C₀ j) k ξ = formNeckRep C₀.A j k ξ := by
  funext p
  simp only [formNeckRep, h1, h1', p1kkNk_hol, p1kkNk_node]

include h1 h1' in
/-- The sum of the neck functions is the same. -/
lemma p1kk6_chi (y : T.X.S) : ∑ j, chiSN (C₀.A.hol j) (C₀.A.s0 j) y =
    ∑ j, chiSN (C.A.hol j) (C.A.s0 j) y := by
  rw [← (p1kkNk C C₀).sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [h1, h1', p1kkNk_hol]

include h1 h1' in
/-- **A smooth function with support in the discs of `C` which is `1` where `∑ χⱼ ≠ 1`**, for the
neck functions of `C₀`. -/
lemma p1kk6_exists_cut : ∃ θ : T.X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ θ ∧
    tsupport θ ⊆ ⋃ i, discSet (C.A.center i) (C.A.ε i) ∧
    ∀ y, (1 - ∑ j, chiSN (C₀.A.hol j) (C₀.A.s0 j) y) * θ y =
      1 - ∑ j, chiSN (C₀.A.hol j) (C₀.A.s0 j) y := by
  set K := tsupport fun y => 1 - ∑ j, chiSN (C.A.hol j) (C.A.s0 j) y
  have hK : K ⊆ ⋃ i, discSet (C.A.center i) (C.A.ε i) :=
    (closure_minimal (NTGlue.support_sub_core C.hG) (isClosed_coreSet T.chartsOnto)).trans
      (core_sub_discSet T.chartsOnto)
  obtain ⟨τ, hτ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (isClosed_tsupport _)
    (fun i : Fin C.A.nd => discSet (C.A.center i) (C.A.ε i)) (fun i => isOpen_discSet _ _) hK
  refine ⟨fun y => ∑ i, τ i y, contMDiff_finsetSum fun i _ => (τ i).contMDiff, ?_, fun y => ?_⟩
  · refine (closure_minimal (t := ⋃ i, tsupport (τ i)) (fun y hy => ?_)
      (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)).trans
        (iUnion_mono fun i => hτ i)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  · rw [p1kk6_chi h1 h1']
    change _ * ∑ i, τ i y = _
    by_cases hy : y ∈ K
    · have h := τ.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport (f := fun y => 1 - ∑ j,
        chiSN (C.A.hol j) (C.A.s0 j) y) hy, zero_mul]

end Neck

/-! ## 3. The forms along the constant map -/

section Const

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {C C₀ : NTChart T c}

/-- The glued form as an sc-operator. -/
theorem p1kk6_exists_phi (C₀ : NTChart T c) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ Φ : ScOperator (fibreBlocks C₀.A δ h0 hmono) (fibreBlocks C₀.A δ h0 hmono),
      ∀ (v : (fibreBlocks C₀.A δ h0 hmono) 0) (ξ ξ' : Form E2 T.X),
        (∀ y, (∑ j, chiSN (C₀.A.hol j) (C₀.A.s0 j) y) • ξ y +
          (1 - ∑ j, chiSN (C₀.A.hol j) (C₀.A.s0 j) y) • ξ' y = ξ y) →
        IsAntiOff jStd T.X (fun _ => (pt 2 : S2)) ξ →
        (∀ i d k, (H.val (fDiscBlock v i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          formDiscRep C₀.A i d k ξ') →
        (∀ j k, (H.val (fNeckBlock v j k) : ℝ × ℝ → ℝ) =ᵐ[cyl] formNeckRep C₀.A j k ξ) →
        IsFormRep ξ (Φ 0 v) := by
  have hC := ntGwIsoCharts_of_ntGlue C₀.hG
  have hT := T.chartsOnto
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hT
  refine ⟨⟨fun n => gwIsoFD_phiL hT hC F (jStd.J (pt 2)) δ h0 hmono n, fun n v => ?_⟩, ?_⟩
  · apply (fibreBlocks C₀.A δ h0 hmono).toBase_injective n
    rw [← ScScale.toBase_succ, gwIsoFD_toBase_phiL, gwIsoFD_toBase_phiL, ScScale.toBase_succ]
  intro v ξ ξ' he ha hd hn
  have hg : IsGlueRep jStd v (fun _ => ξ') (fun _ => ξ) :=
    ⟨fun i d k => ⟨_, hd i d k, fun _ _ => rfl⟩, fun j k => ⟨_, hn j k, fun _ _ => rfl⟩,
      fun j x _ => ha _ (T.ntPolar_offNode C₀.hA C₀.hG j x)⟩
  have hΞ : glueForm F (fun _ => ξ') (fun _ => ξ) = ξ := by
    funext y
    have h := F.hsum y
    have h' : ∑ i, F.ρ i y = 1 - ∑ j, chiSN (C₀.A.hol j) (C₀.A.s0 j) y := by linarith
    simp only [glueForm]
    rw [← Finset.sum_smul, ← Finset.sum_smul, h', add_comm]
    exact he y
  have h := gwIsoFD_isFormRep_phi hT hC F jStd hg
  rw [hΞ] at h
  refine isFormRep_congr ?_ ?_ h
  · intro i d k p
    by_cases hp : discCut p = 0
    · simp [formDiscRep, hp]
    have hoff := C₀.A.disc_avoid i p (discD_of_discCut_ne hp)
    simp only [formDiscRep, formAt_of_const (fun _ => rfl), projF_of_mem (ha _ hoff)]
  · intro j k x
    simp only [formNeckRep, NodalSurface.formInPolar,
      projF_of_mem (ha _ (T.ntPolar_offNode C₀.hA C₀.hG j x))]

/-- The neck blocks of `C`, in the numbering of `C₀`. -/
theorem p1kk6_exists_perm (C C₀ : NTChart T c) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ N : ScOperator (fibreBlocks C.A δ h0 hmono) (fibreBlocks C₀.A δ h0 hmono), ∀ v,
      (∀ i d k, fDiscBlock (N 0 v) i d k = 0) ∧
      ∀ j k, fNeckBlock (N 0 v) j k = fNeckBlock v (p1kkNk C C₀ j) k :=
  ⟨⟨fun n => (0 : (fibreBlocks C.A δ h0 hmono) n →L[ℝ] _).prod
      (ContinuousLinearMap.pi fun jk : Fin C₀.A.nn × Fin (Module.finrank ℝ E2) =>
        (ContinuousLinearMap.proj (p1kkNk C C₀ jk.1, jk.2)).comp
          (ContinuousLinearMap.snd ℝ _ _)), fun n _ => Prod.ext
      (map_zero ((finPiSc fun _ : Ix C₀.A => Neck.scCylOff 2 δ h0 hmono).incl n)) rfl⟩,
    fun _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- **The change of atlas for the forms anti-linear along the constant map**, for every sequence of
weights. -/
theorem p1kk6_exists_const (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ S : ScOperator (fibreBlocks C.A δ h0 hmono) (fibreBlocks C₀.A δ h0 hmono),
      ∀ (ξ : Form E2 T.X) (v : (fibreBlocks C.A δ h0 hmono) 0),
        IsAntiOff jStd T.X (fun _ => (pt 2 : S2)) ξ → IsFormRep ξ v → IsFormRep ξ (S 0 v) := by
  obtain ⟨θ, hθ, hs, hθ1⟩ := p1kk6_exists_cut h1 h1'
  obtain ⟨K, hK⟩ := p1kk6_exists_disc (A := C₀.A) (B := C.A) T.chartsOnto contMDiff_const
    (fun _ _ _ => mem_extChartAt_source _) hθ hs δ h0 hmono
  obtain ⟨N, hN⟩ := p1kk6_exists_perm C C₀ δ h0 hmono
  obtain ⟨Φ, hΦ⟩ := p1kk6_exists_phi C₀ δ h0 hmono
  refine ⟨Φ.comp (K + N), fun ξ v ha hv => ?_⟩
  obtain ⟨k1, k2⟩ := hK ξ v hv
  obtain ⟨n1, n2⟩ := hN v
  refine hΦ ((K + N) 0 v) ξ (fun y => θ y • ξ y) (fun y => ?_) ha (fun i d k => ?_) fun j k => ?_
  · rw [smul_smul, hθ1, ← add_smul, add_sub_cancel, one_smul]
  · have e : fDiscBlock ((K + N) 0 v) i d k = fDiscBlock (K 0 v) i d k := by
      change fDiscBlock (K 0 v) i d k + fDiscBlock (N 0 v) i d k = _
      rw [n1, add_zero]
    rw [e]; exact k1 i d k
  · have e : fNeckBlock ((K + N) 0 v) j k = fNeckBlock v (p1kkNk C C₀ j) k := by
      change fNeckBlock (K 0 v) j k + fNeckBlock (N 0 v) j k = _
      rw [k2, zero_add, n2]
    rw [e]
    exact (hv.2 _ k).trans (EventuallyEq.of_eq (p1kk6_neckRep h1 h1' j k ξ))

end Const

/-! ## 4. The forms along the centre -/

section Centre

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {C C₀ : NTChart T c}

/-- **The change of atlas for the forms along the centre**: an sc-operator between the blocks of two
charts, for the weights of `C`, which maps the representatives of a form anti-linear along `c.fold`
to representatives of the same form. -/
theorem p1kk_exists_forms (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1) :
    ∃ S : ScOperator (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono)
        (fibreBlocks (p1kkRe C C₀).ntAtlas C.δ C.h0 C.hmono),
      ∀ (ξ : Form E2 T.X) (v : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsAntiOff jStd T.X c.fold ξ → IsFormRep ξ v → IsFormRep ξ (S 0 v) := by
  set C' := p1kkRe C C₀ with hC'
  obtain ⟨K, hK⟩ := p1kk6_exists_disc (A := C'.ntAtlas) (B := C.ntAtlas) T.chartsOnto
    c.contMDiff_fold (nt_discsInCharts C') ntKap_contMDiff
    (fun x hx => mem_iUnion.2 (ntKap_tsupport C hx)) C.δ C.h0 C.hmono
  obtain ⟨S, hS⟩ := p1kk6_exists_const (C := C) (C₀ := C') h1 h1' C.δ C.h0 C.hmono
  set h3 := ntSum3_for C'
  set h4 := ntSum4_for C
  let U : ScOperator (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono)
      (fibreBlocks C'.ntAtlas C.δ C.h0 C.hmono) := (ntUpFB C' h3).comp (S.comp (ntDnFB C h4))
  refine ⟨U + K, fun ξ v ha hv => ?_⟩
  obtain ⟨k1, k2⟩ := hK ξ v hv
  have r1 : IsFormRep (A := C'.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntUpF c (ntSumCut T (19 / 25) (39 / 50))
        (ntDownF c (ntSumCut T (21 / 25) (43 / 50)) ξ)) (U 0 v) := by
    change IsFormRep (A := C'.ntAtlas) _ (ntUpFB C' h3 0 (S 0 (ntDnFB C h4 0 v)))
    rw [ntUpFB_zero, ntDnFB_zero]
    exact ntUpF_isFormRep C' h3 (hS _ _ (ntDownF_anti h4.supp ha) (ntDownF_isFormRep C h4 hv))
  have r2 : IsFormRep (A := C'.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun y => ntKap T y • ξ y) (K 0 v) := by
    refine ⟨k1, fun j k => ?_⟩
    rw [k2, nt_formNeckRep_zero C' (ξ := fun y => ntKap T y • ξ y) (fun y hy => by simp [hy]) j k]
    exact val_zero_ae
  have h := r1.add r2
  rw [nt_decomp_form C ξ] at h
  exact h

/-- **The fibres of two tree charts at the same centre**: an sc-operator which maps the
representatives of a form to the representatives of the same form. -/
theorem p1kk_exists_fib (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1) :
    ∃ S : ScOperator (ntFib C) (ntFib (p1kkRe C C₀)),
      ∀ (ξ : Form E2 T.X) (w : (ntFib C) 0), IsAntiOff jStd T.X c.fold ξ →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 →
        IsFormRep (A := (p1kkRe C C₀).ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ
          (S 0 w).1 := by
  obtain ⟨S, hS⟩ := p1kk_exists_forms h1 h1'
  let R : ScOperator (ntFib C) (fibreBlocks (p1kkRe C C₀).ntAtlas C.δ C.h0 C.hmono) :=
    S.comp ⟨fun n => ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).levelSub
      (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) n).subtypeL, fun _ _ => rfl⟩
  have hR : ∀ w : (ntFib C) 0, R 0 w = S 0 w.1 := fun _ => rfl
  have hmem : ∀ w : (ntFib C) 0, R 0 w ∈ fibreSpace jStd (p1kkRe C C₀).ntAtlas C.δ C.h0 C.hmono :=
    fun w => by
      obtain ⟨ξ, ha, hr⟩ := (ntFib_mem_iff C 0 w.1).1 w.2
      rw [fibreSpace_eq_formsSub]
      exact ⟨ξ, ha, hS ξ _ ha hr⟩
  exact ⟨p1ccCod R (nt_formsDense (p1kkRe C C₀)) hmem, fun ξ w ha hr => hS ξ _ ha hr⟩

end Centre

end GWMemoir
