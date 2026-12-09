import GWMemoir.Torus4GlobK3

/-!
# The transfers between the nodal and the sphere atlas, IV: assembly, and `T4kTransIn`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

* `t4kkι b`, `t4kkExt b f`: the sphere `b` of `twoSpheres` (`true` the first, `false` the
  second) and the section equal to `f` on it and `0` on the other; the disc charts and the
  standard neck charts centred on the sphere `b` (`t4kk_discPt_side`, `t4kk_polar_side`).
* `t4kk_assemble`: block operators on every level that agree along the inclusions (`ValEqB`)
  give an sc-operator between the block spaces of two atlases.
* `t4kk_in_disc`, `t4kk_in_neck`: the disc and neck blocks of `t4kkExt b (φ ξ)` on an atlas of
  `twoSpheres` with the standard neck charts, from the blocks of `ξ` on an atlas of `sphere3`:
  the disc pieces of `GWMemoir.Torus4GlobK1` and the neck pieces of `GWMemoir.Torus4GlobK2`,
  with a partition of unity subordinate to the discs of the sphere atlas.  The neck pieces are
  compact because `φ` vanishes near `e₂`; the weights of the neck blocks play no role on them.
* **`t4kk_transIn`**: `T4kTransIn` for every atlas of `twoSpheres` with the standard neck charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The two spheres -/

section Side

variable {E : Type} [NormedAddCommGroup E]

/-- The sphere `b` of `twoSpheres`. -/
def t4kkι : Bool → S2 → twoSpheres.S
  | true => Sum.inl
  | false => Sum.inr

/-- The section equal to `f` on the sphere `b` and `0` on the other. -/
def t4kkExt : Bool → (S2 → E) → Section E twoSpheres
  | true, f => Sum.elim f 0
  | false, f => Sum.elim 0 f

lemma t4kkExt_same (b : Bool) (f : S2 → E) (y : S2) : t4kkExt b f (t4kkι b y) = f y := by
  cases b <;> rfl

lemma t4kkExt_other {b b' : Bool} (h : b' ≠ b) (f : S2 → E) (y : S2) :
    t4kkExt b f (t4kkι b' y) = 0 := by
  cases b <;> cases b' <;> first | exact absurd rfl h | rfl

lemma t4kk_exists_side (c : twoSpheres.S) : ∃ b z, c = t4kkι b z := by
  rcases c with z | z
  exacts [⟨true, z, rfl⟩, ⟨false, z, rfl⟩]

lemma t4kk_discPt_side (b : Bool) (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (t4kkι b z) ε p = t4kkι b (sphere3.discPt z ε p) := by
  cases b
  exacts [t4kk_discPt_inr z ε p, t4kk_discPt_inl z ε p]

lemma t4kk_polar_side (b : Bool) (p : ℝ × ℝ) :
    twoSpheres.polar (nodeChart (t4kkι b (pt 2))) p = t4kkι b (t4kkP 0 0 p) := by
  cases b
  exacts [t4kk_polar_std_inr p, t4kk_polar_std_inl p]

lemma t4kk_mem_discSet_side (b : Bool) (z y : S2) (ε : ℝ) :
    t4kkι b y ∈ discSet (X := twoSpheres) (t4kkι b z) ε ↔ y ∈ discSet (X := sphere3) z ε := by
  cases b
  exacts [t4kk_mem_discSet_inr z y ε, t4kk_mem_discSet_inl z y ε]

lemma t4kk_not_mem_discSet_side {b b' : Bool} (h : b' ≠ b) (z y : S2) (ε : ℝ) :
    t4kkι b y ∉ discSet (X := twoSpheres) (t4kkι b' z) ε := by
  cases b <;> cases b'
  · exact absurd rfl h
  · exact t4kk_not_mem_discSet_inl_inr z y ε
  · exact t4kk_not_mem_discSet_inr_inl z y ε
  · exact absurd rfl h

lemma t4kk_contMDiff_ι (b : Bool) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (t4kkι b) := by
  cases b
  exacts [ContMDiff.inr, ContMDiff.inl]

lemma t4kkP_zero_shift (s₀ θ : ℝ) (x : ℝ × ℝ) :
    t4kkP 0 0 (x.1 + s₀, x.2 - θ) = t4kkP s₀ (-θ) x := by
  simp only [t4kkP, add_zero, sub_eq_add_neg]

lemma t4kkP_zero_shift' (s₀ : ℝ) (x : ℝ × ℝ) : t4kkP 0 0 (x.1 + s₀, x.2) = t4kkP s₀ 0 x := by
  simp only [t4kkP, add_zero]

end Side

/-! ## 2. Sc-operators between block spaces from their blocks -/

section Assemble

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
variable {m m' : ℕ} {X : NodalSurface m} {Y : NodalSurface m'} {q : Q} {q' : Q'}
  {B : SectionAtlas (E := E) X (fun _ => q)} {A : SectionAtlas (E := E) Y (fun _ => q')}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma t4kk_valEqB_secProjL (n : ℕ) (ik : Fin B.nd × Fin (Module.finrank ℝ E)) :
    ValEqB n (secProjL δs h0s hmonos n ik) (secProjL δs h0s hmonos 0 ik) :=
  fun v => (val_blocks_toBase n v ik).symm

lemma t4kk_valEqB_neckWL (n : ℕ) (jk : Fin B.nn × Fin (Module.finrank ℝ E)) :
    ValEqB n (neckWL δs h0s hmonos n jk) (neckWL δs h0s hmonos 0 jk) :=
  fun v => (val_neck_toBase δs h0s hmonos n v jk).symm

lemma t4kk_neckCL_eq (n : ℕ) (jk : Fin B.nn × Fin (Module.finrank ℝ E))
    (v : (blocks B δs h0s hmonos) n) :
    neckCL δs h0s hmonos n jk v =
      neckCL δs h0s hmonos 0 jk ((blocks B δs h0s hmonos).toBase n v) :=
  (const_neck_toBase δs h0s hmonos n v jk).symm

lemma t4kk_valEqB_zero {k l : ℕ} {d e : ℝ} {hd : 0 ≤ d} {he : 0 ≤ e} (n : ℕ) :
    ValEqB (A := B) (δ := δs) (h0 := h0s) (hmono := hmonos) n
      (0 : (blocks B δs h0s hmonos) n →L[ℝ] H k hd) (0 : (blocks B δs h0s hmonos) 0 →L[ℝ] H l he) :=
  fun v => by simp

variable (δs h0s hmonos δ h0 hmono) in
/-- **Assembly**: disc blocks, neck constants and neck remainders on every level, agreeing along
the inclusions, are the blocks of an sc-operator. -/
theorem t4kk_assemble
    (Td : ∀ n, Fin A.nd × Fin (Module.finrank ℝ E) →
      (blocks B δs h0s hmonos) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (hTd : ∀ n ik, ValEqB n (Td n ik) (Td 0 ik))
    (Tc : ∀ n, Fin A.nn × Fin (Module.finrank ℝ E) → (blocks B δs h0s hmonos) n →L[ℝ] ℝ)
    (hTc : ∀ n jk v, Tc n jk v = Tc 0 jk ((blocks B δs h0s hmonos).toBase n v))
    (Tw : ∀ n, Fin A.nn × Fin (Module.finrank ℝ E) →
      (blocks B δs h0s hmonos) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (hTw : ∀ n jk, ValEqB n (Tw n jk) (Tw 0 jk)) :
    ∃ G : ScOperator (blocks B δs h0s hmonos) (blocks A δ h0 hmono),
      ∀ v, (∀ ik, (G 0 v).1 ik = Td 0 ik v) ∧ ∀ jk, (G 0 v).2 jk = (Tc 0 jk v, Tw 0 jk v) := by
  let T : ∀ n, (blocks B δs h0s hmonos) n →L[ℝ] (blocks A δ h0 hmono) n := fun n =>
    (ContinuousLinearMap.pi fun ik => Td n ik).prod
      (ContinuousLinearMap.pi fun jk => (Tc n jk).prod (Tw n jk))
  have hop : IsScOperator (T 0) := fun n => ⟨T n, fun v => by
    refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
    · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      refine (val_blocks_toBase n _ ik).trans ?_
      exact hTd n ik v
    · rw [neck_blocks_toBase]
      refine Prod.ext (hTc n jk v) ?_
      apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      refine (Neck.val_toBase δ h0 hmono n _).trans ?_
      exact hTw n jk v⟩
  refine ⟨hop.toScOperator, fun v => ⟨fun ik => ?_, fun jk => ?_⟩⟩
  · rw [IsScOperator.toScOperator_zero]; rfl
  · rw [IsScOperator.toScOperator_zero]; rfl

end Assemble

/-! ## 3. The transfer to the nodal atlas -/

section TransIn

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma t4kk_partition (As : SectionAtlas (E := E) sphere3 (fun _ => q')) :
    ∃ ρ : SmoothPartitionOfUnity (Fin As.nd) 𝓘(ℝ, E2) S2 univ,
      ∀ j, tsupport (ρ j) ⊆ discSet (X := sphere3) (As.center j) (As.ε j) :=
  exists_partition (X := sphere3) rfl sphere3_chartsOnto As

lemma t4kk_sum_rho {ι : Type} [Fintype ι] (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E2) S2 univ)
    (y : S2) : ∑ j, ρ j y = 1 := by
  have h := ρ.sum_eq_one (x := y) (mem_univ _)
  rwa [finsum_eq_sum_of_fintype] at h

/-- The smooth function `φ ρ_j`. -/
def t4kkMulρ (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) {ι : Type} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E2) S2 univ) (j : ι) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  φ * ρ j

lemma t4kkMulρ_apply (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) {ι : Type} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E2) S2 univ) (j : ι) (y : S2) :
    t4kkMulρ φ ρ j y = φ y * ρ j y := rfl

lemma t4kk_tsupport_mulρ (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) {ι : Type} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E2) S2 univ) (j : ι) :
    tsupport (t4kkMulρ φ ρ j) ⊆ tsupport (ρ j) :=
  tsupport_mul_subset_right (f := (φ : S2 → ℝ)) (g := (ρ j : S2 → ℝ))

lemma t4kk_sum_mulρ (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) {ι : Type} [Fintype ι]
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E2) S2 univ) (y : S2) :
    ∑ j, t4kkMulρ φ ρ j y = φ y := by
  simp only [t4kkMulρ_apply, ← Finset.mul_sum, t4kk_sum_rho, mul_one]

lemma t4kk_rep_disc {ξ : S2 → E} {x : (blocks As δs h0s hmonos) 0} (hr : IsRep (A := As) ξ x)
    (j : Fin As.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val (secProjL δs h0s hmonos 0 (j, k) x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun q => discCut q * crd k (ξ (sphere3.discPt (As.center j) (As.ε j) q)) :=
  (hr.1 j k).trans (Eventually.of_forall fun q => discRep_const (fun _ => rfl) As j k ξ q)

variable (δs h0s hmonos δ h0 hmono) in
/-- **The disc blocks of the nodal atlas from the sphere atlas.** -/
theorem t4kk_in_disc (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (i : Fin A.nd) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (blocks As δs h0s hmonos) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n),
      (∀ n k, ValEqB n (T n k) (T 0 k)) ∧
      ∀ (ξ : S2 → E) (x : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ x → ∀ k,
        (H.val (T 0 k x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          discRep A i k (t4kkExt b (fun y => φ y • ξ y)) := by
  obtain ⟨b', z, hz⟩ := t4kk_exists_side (A.center i)
  by_cases hb : b' = b
  · subst hb
    obtain ⟨ρ, hρ⟩ := t4kk_partition As
    choose D a ha haK hD using fun j : Fin As.nd =>
      t4kk_discPiece (z := z) (A.ε_pos i).ne' (As.ε_pos j).ne'
        ((t4kk_tsupport_mulρ φ ρ j).trans (hρ j))
    refine ⟨fun n k => ∑ j, ((D j).op (3 + n) (Neck.δ_nonneg δs h0s hmonos n) (ha j) (haK j)
        (Neck.δ_nonneg δ h0 hmono n)).comp (secProjL δs h0s hmonos n (j, k)),
      fun n k => ValEqB.sum _ fun j => (valEq_op _ _ _).compB (t4kk_valEqB_secProjL n _),
      fun ξ x hr k => ?_⟩
    have h1 : ∀ j, (H.val ((D j).op (3 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (ha j) (haK j)
        (Neck.δ_nonneg δ h0 hmono 0) (secProjL δs h0s hmonos 0 (j, k) x)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun p => discCut p * t4kkMulρ φ ρ j (sphere3.discPt z (A.ε i) p) *
          crd k (ξ (sphere3.discPt z (A.ε i) p)) := fun j =>
      (ChartChange.coeFn_op (ha j) (haK j) (Neck.δ_nonneg δ h0 hmono 0) _).trans
        (hD j (fun y => crd k (ξ y)) _ (t4kk_rep_disc hr j k))
    have e : (∑ j, ((D j).op (3 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (ha j) (haK j)
        (Neck.δ_nonneg δ h0 hmono 0)).comp (secProjL δs h0s hmonos 0 (j, k))) x =
        ∑ j, (D j).op (3 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (ha j) (haK j)
          (Neck.δ_nonneg δ h0 hmono 0) (secProjL δs h0s hmonos 0 (j, k) x) := by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
    rw [e]
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h1] with p hp1 hp2
    rw [hp1, Finset.sum_congr rfl fun j _ => hp2 j, discRep_const (fun _ => rfl), hz,
      t4kk_discPt_side]
    erw [t4kkExt_same]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, map_smul, smul_eq_mul]
    erw [t4kk_sum_mulρ]
    ring
  · refine ⟨fun _ _ => 0, fun n k => t4kk_valEqB_zero n, fun ξ x _ k => ?_⟩
    refine (val_zero_ae (k := 3 + 0)).trans (Eventually.of_forall fun p => ?_)
    rw [Pi.zero_apply, discRep_const (fun _ => rfl), hz, t4kk_discPt_side]
    erw [t4kkExt_other hb]
    simp

lemma t4kk_node_side (hA : IsStdNeck A) (j : Fin A.nn) :
    ∃ b, A.node j = t4kkι b (pt 2) ∧ A.hol j = nodeChart (t4kkι b (pt 2)) := by
  rcases A.node_cases j with h | h
  · exact ⟨true, h, (hA j).trans (by rw [h]; rfl)⟩
  · exact ⟨false, h, (hA j).trans (by rw [h]; rfl)⟩

lemma t4kk_neckConst_ext (hA : IsStdNeck A) {φ : S2 → ℝ} (hφ : φ (pt 2) = 0) (b : Bool)
    (ξ : S2 → E) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    neckConst A j k (t4kkExt b (fun y => φ y • ξ y)) = 0 := by
  obtain ⟨b', hn, -⟩ := t4kk_node_side hA j
  unfold neckConst
  rw [hn]
  by_cases hb : b' = b
  · subst hb; rw [t4kkExt_same, hφ, zero_smul, map_zero]
  · rw [t4kkExt_other hb, map_zero]

variable (δs h0s hmonos δ h0 hmono) in
/-- **The neck blocks of the nodal atlas from the sphere atlas**, for `φ` vanishing near `e₂`. -/
theorem t4kk_in_neck (hA : IsStdNeck A) (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) (j : Fin A.nn) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (blocks As δs h0s hmonos) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n),
      (∀ n k, ValEqB n (T n k) (T 0 k)) ∧
      ∀ (ξ : S2 → E) (x : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ x → ∀ k,
        (H.val (T 0 k x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          neckRep A j k (t4kkExt b (fun y => φ y • ξ y)) := by
  have hφ2 : φ (pt 2) = 0 := hφ.self_of_nhds
  obtain ⟨b', hn, hh⟩ := t4kk_node_side hA j
  by_cases hb : b' = b
  · subst hb
    obtain ⟨ρ, hρ⟩ := t4kk_partition As
    obtain ⟨S₁, hS₁⟩ := t4kk_far_zero hφ (A.s0 j)
    have hfar : ∀ j' β (y : ℝ × ℝ), S₁ < y.1 → t4kkMulρ φ ρ j' (t4kkP (A.s0 j) β y) = 0 :=
      fun j' β y hy => by rw [t4kkMulρ_apply, hS₁ β y hy, zero_mul]
    choose D c hc hcK hD using fun (j' : Fin As.nd) (a : Fin 2) =>
      t4kk_neckPiece (As.ε_pos j').ne' (A.s0 j) a
        ((t4kk_tsupport_mulρ φ ρ j').trans (hρ j')) (hfar j')
    refine ⟨fun n k => ∑ j', ∑ a, (Neck.shH 0 (thetaN a)).comp
        (((D j' a).op (3 + n) (Neck.δ_nonneg δs h0s hmonos n) (hc j' a) (hcK j' a)
          (Neck.δ_nonneg δ h0 hmono n)).comp (secProjL δs h0s hmonos n (j', k))),
      fun n k => ValEqB.sum _ fun j' => ValEqB.sum _ fun a =>
        (valEq_shH _ _).compB ((valEq_op _ _ _).compB (t4kk_valEqB_secProjL n _)),
      fun ξ x hr k => ?_⟩
    set F : S2 → ℝ := fun y => crd k (ξ y)
    have h1 : ∀ j' a, (H.val (Neck.shH 0 (thetaN a) ((D j' a).op (3 + 0)
        (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a) (hcK j' a) (Neck.δ_nonneg δ h0 hmono 0)
          (secProjL δs h0s hmonos 0 (j', k) x))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => t4kkNd (A.s0 j) a (t4kkMulρ φ ρ j') (Neck.shT 0 (thetaN a) y) *
          F (t4kkP (A.s0 j) 0 y) := fun j' a => by
      refine (Neck.val_shH 0 (thetaN a) _).trans ?_
      have h2 := (Neck.measurePreserving_shT 0 (thetaN a)).quasiMeasurePreserving.ae_eq_comp
        ((ChartChange.coeFn_op (hc j' a) (hcK j' a) (Neck.δ_nonneg δ h0 hmono 0) _).trans
          (hD j' a F _ (t4kk_rep_disc hr j' k)))
      refine h2.trans (Eventually.of_forall fun y => ?_)
      simp only [Function.comp, t4kkP_shT]
    have e : (∑ j', ∑ a, (Neck.shH 0 (thetaN a)).comp
        (((D j' a).op (3 + 0) (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a) (hcK j' a)
          (Neck.δ_nonneg δ h0 hmono 0)).comp (secProjL δs h0s hmonos 0 (j', k)))) x =
        ∑ j', ∑ a, Neck.shH 0 (thetaN a) ((D j' a).op (3 + 0) (Neck.δ_nonneg δs h0s hmonos 0)
          (hc j' a) (hcK j' a) (Neck.δ_nonneg δ h0 hmono 0)
            (secProjL δs h0s hmonos 0 (j', k) x)) := by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
    rw [e]
    have h3 : ∀ j', (H.val (∑ a, Neck.shH 0 (thetaN a) ((D j' a).op (3 + 0)
        (Neck.δ_nonneg δs h0s hmonos 0) (hc j' a) (hcK j' a) (Neck.δ_nonneg δ h0 hmono 0)
          (secProjL δs h0s hmonos 0 (j', k) x))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => ∑ a, t4kkNd (A.s0 j) a (t4kkMulρ φ ρ j') (Neck.shT 0 (thetaN a) y) *
          F (t4kkP (A.s0 j) 0 y) := fun j' => by
      filter_upwards [coeFn_sumH _ _, ae_all_iff.2 (h1 j')] with y hy1 hy2
      rw [hy1]; exact Finset.sum_congr rfl fun a _ => hy2 a
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h3] with y hy1 hy2
    rw [hy1, Finset.sum_congr rfl fun j' _ => hy2 j', neckRep, hh, t4kk_polar_side,
      t4kkExt_same]
    have hc0 : neckConst A j k (t4kkExt b' (fun y => φ y • ξ y)) = 0 :=
      t4kk_neckConst_ext hA hφ2 b' ξ j k
    rw [hc0, tcc_const, t4kkP_zero_shift', sub_zero, map_smul, smul_eq_mul]
    have e2 : ∀ j' a, t4kkNd (A.s0 j) a (t4kkMulρ φ ρ j') (Neck.shT 0 (thetaN a) y) =
        cutT (Neck.rot (thetaN a) y.2) * tauT a (Neck.rot (thetaN a) y.2 + thetaN a) *
          (Real.smoothTransition y.1 * t4kkMulρ φ ρ j' (t4kkP (A.s0 j) 0 y)) := by
      intro j' a
      unfold t4kkNd
      rw [t4kkP_shT]
      simp only [Neck.shT, sub_zero]
      ring
    simp only [e2]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_cutT_tauT, one_mul, ← Finset.mul_sum, t4kk_sum_mulρ]
    ring
  · refine ⟨fun _ _ => 0, fun n k => t4kk_valEqB_zero n, fun ξ x _ k => ?_⟩
    refine (val_zero_ae (k := 3 + 0)).trans (Eventually.of_forall fun y => ?_)
    rw [Pi.zero_apply, neckRep, hh, t4kk_polar_side, t4kkExt_other hb, t4kk_neckConst_ext hA hφ2 b ξ j k]
    simp

variable (As δs h0s hmonos A δ h0 hmono) in
/-- **The transfer to the nodal atlas, on one sphere**: for `φ` smooth and vanishing near `e₂`, an
sc-operator from the blocks of an atlas of `sphere3` to the blocks of an atlas of `twoSpheres`
with the standard neck charts, mapping the representatives of `ξ` to those of `φ ξ` on the
sphere `b` and `0` on the other. -/
theorem t4kk_transIn_side (hA : IsStdNeck A) (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) :
    ∃ G : ScOperator (blocks As δs h0s hmonos) (blocks A δ h0 hmono),
      ∀ (ξ : S2 → E) (x : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ x →
        IsRep (A := A) (t4kkExt b (fun y => φ y • ξ y)) (G 0 x) := by
  choose Td hTd hTdr using fun i => t4kk_in_disc δs h0s hmonos δ h0 hmono (As := As) (A := A) b φ i
  choose Tw hTw hTwr using fun j =>
    t4kk_in_neck δs h0s hmonos δ h0 hmono (As := As) hA b φ hφ j
  obtain ⟨G, hG⟩ := t4kk_assemble δs h0s hmonos δ h0 hmono (A := A)
    (fun n ik => Td ik.1 n ik.2) (fun n ik => hTd ik.1 n ik.2) (fun _ _ => 0)
    (fun _ _ _ => rfl) (fun n jk => Tw jk.1 n jk.2) (fun n jk => hTw jk.1 n jk.2)
  refine ⟨G, fun ξ x hr => ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩⟩
  · change (H.val ((G 0 x).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [(hG x).1 (i, k)]
    exact hTdr i ξ x hr k
  · change ((G 0 x).2 (j, k)).1 = _
    rw [(hG x).2 (j, k), t4kk_neckConst_ext hA hφ.self_of_nhds b ξ j k]
    rfl
  · change (H.val ((G 0 x).2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [(hG x).2 (j, k)]
    exact hTwr j ξ x hr k

/-- **`T4kTransIn`** for every atlas of `twoSpheres` with the standard neck charts. -/
theorem t4kk_transIn (hA : IsStdNeck A) : T4kTransIn As δs h0s hmonos A δ h0 hmono := by
  intro φ hφ
  obtain ⟨G₁, hG₁⟩ := t4kk_transIn_side As δs h0s hmonos A δ h0 hmono hA true φ hφ
  obtain ⟨G₂, hG₂⟩ := t4kk_transIn_side As δs h0s hmonos A δ h0 hmono hA false φ hφ
  exact ⟨G₁, G₂, fun ξ x hr _ => ⟨hG₁ ξ x hr, hG₂ ξ x hr⟩⟩

end TransIn

end GWMemoir
