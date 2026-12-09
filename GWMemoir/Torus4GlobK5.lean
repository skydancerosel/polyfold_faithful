import GWMemoir.Torus4GlobK4

/-!
# The transfers between the nodal and the sphere atlas, V: the pieces of `T4kTransOut`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

For an atlas `A` of `twoSpheres` with the standard neck charts and the glueing charts, the
section `φ η_b + (1 - φ) η_b(e₂)` on a disc `(z, ε)` of `S²` (`η_b` the restriction of `η` to the
sphere `b`, `φ` vanishing near `e₂`) is the sum, over the partition `Σ ρ_i + Σ χ_j = 1` of
`GWMemoir.GlueDataNodes.exists_rho_neck`, of three kinds of pieces:

* `t4kk_out_disc`: `φ ρ_i η_b` from the disc block `i` of `A` (`GWMemoir.Torus4GlobK1`);
* `t4kk_out_neck`: `φ χ_j (η_b - η_b(e₂))` from the neck block `j`, on the two angular pieces
  (`GWMemoir.Torus4GlobK3`); the neck function `χ_j` read on the sphere `b` is `t4kkχ s₀ j`;
* `t4kk_out_const`: `(1 - Σ φ ρ_i) η_b(e₂)` from the constant of a neck block at `ι_b(e₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The neck function on one sphere -/

section NeckFun

/-- The neck function of `σ₋₁` with shift `s₀`, as a smooth function on `S²`. -/
def t4kkχ (s₀ : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨chiSN (X := sphere3) t4kkH s₀,
    contMDiff_chiSN t4kkH_target t4kkH_symm_contMDiff.continuous fun _ hy => t4kkH_contMDiffAt hy⟩

lemma t4kkχ_apply (s₀ : ℝ) (y : S2) : t4kkχ s₀ y = chiSN (X := sphere3) t4kkH s₀ y := rfl

lemma t4kk_nodeChart_source (b b' : Bool) (y : S2) :
    t4kkι b' y ∈ (nodeChart (t4kkι b (pt 2))).source ↔ b' = b ∧ y ∈ t4kkH.source := by
  cases b <;> cases b' <;>
    simp [t4kkι, nodeChart, holChartInl, holChartInr,
      OpenPartialHomeomorph.lift_openEmbedding_source] <;>
    first | exact Sum.inl_injective.mem_set_image | exact Sum.inr_injective.mem_set_image |
      (rintro ⟨_, _, h⟩; cases h)

lemma t4kk_nodeChart_apply (b : Bool) (y : S2) :
    nodeChart (t4kkι b (pt 2)) (t4kkι b y) = t4kkH y := by
  cases b
  exacts [congrFun holChartInr_comp y, congrFun holChartInl_comp y]

lemma t4kk_chiSN_same (b : Bool) (s₀ : ℝ) (y : S2) :
    chiSN (X := twoSpheres) (nodeChart (t4kkι b (pt 2))) s₀ (t4kkι b y) = t4kkχ s₀ y := by
  rw [t4kkχ_apply]
  unfold chiSN
  split_ifs with h1 h2 h2
  · exact congrArg (fun w : ℂ => gN s₀ (‖w‖ ^ 2)) (t4kk_nodeChart_apply b y)
  · exact absurd ((t4kk_nodeChart_source b b y).1 h1).2 h2
  · exact absurd ((t4kk_nodeChart_source b b y).2 ⟨rfl, h2⟩) h1
  · rfl

lemma t4kk_chiSN_other {b b' : Bool} (h : b' ≠ b) (s₀ : ℝ) (y : S2) :
    chiSN (X := twoSpheres) (nodeChart (t4kkι b (pt 2))) s₀ (t4kkι b' y) = 0 := by
  unfold chiSN
  exact if_neg fun hy => h ((t4kk_nodeChart_source b b' y).1 hy).1

lemma t4kk_ne_pt2_of_mem_tsupport {φ : S2 → ℝ} (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {y : S2}
    (hy : y ∈ tsupport φ) : y ≠ pt 2 := by
  rintro rfl
  exact (notMem_tsupport_iff_eventuallyEq.2 hφ) hy

/-- The support of `φ χ` lies in the neck region off `e₂`. -/
lemma t4kk_neckSupp {φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0)
    (s₀ : ℝ) : T4kkNeckSupp s₀ (φ * t4kkχ s₀ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) := by
  intro y hy
  have hy1 : y ∈ tsupport φ := tsupport_mul_subset_left (f := (φ : S2 → ℝ))
    (g := (t4kkχ s₀ : S2 → ℝ)) hy
  have hy2 : y ∈ zSet (X := sphere3) t4kkH s₀ :=
    tsupport_chiSN_sub (X := sphere3) t4kkH_symm_contMDiff.continuous
      (tsupport_mul_subset_right (f := (φ : S2 → ℝ)) (g := (t4kkχ s₀ : S2 → ℝ)) hy)
  have hsrc : y ∈ t4kkH.source := zSet_sub t4kkH_target hy2
  refine ⟨hsrc, fun h0 => t4kk_ne_pt2_of_mem_tsupport hφ hy1 ?_,
    (norm_le_of_mem_zSet t4kkH_target hy2).trans_lt (rN_lt s₀)⟩
  rw [← t4kkH.left_inv hsrc, h0, t4kkH_symm_zero]

end NeckFun

/-! ## 2. The pieces -/

section Pieces

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The smooth function `φ · (ρ ∘ ι_b)` on `S²`. -/
def t4kkMulA (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (b : Bool)
    (ρ : C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => φ y * ρ (t4kkι b y), φ.contMDiff.mul (ρ.contMDiff.comp (t4kk_contMDiff_ι b))⟩

lemma t4kkMulA_apply (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (b : Bool)
    (ρ : C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯) (y : S2) :
    t4kkMulA φ b ρ y = φ y * ρ (t4kkι b y) := rfl

lemma t4kk_tsupport_mulA (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (b : Bool)
    {ρ : C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯} {z : S2} {ε : ℝ}
    (hρ : tsupport ρ ⊆ discSet (X := twoSpheres) (t4kkι b z) ε) :
    tsupport (t4kkMulA φ b ρ) ⊆ discSet (X := sphere3) z ε := by
  intro y hy
  have h1 : y ∈ tsupport ((ρ : twoSpheres.S → ℝ) ∘ t4kkι b) :=
    tsupport_mul_subset_right (f := (φ : S2 → ℝ)) (g := (ρ : twoSpheres.S → ℝ) ∘ t4kkι b) hy
  have h2 := tsupport_comp_subset_preimage (ρ : twoSpheres.S → ℝ)
    (t4kk_contMDiff_ι b).continuous h1
  exact (t4kk_mem_discSet_side b z y ε).1 (hρ h2)

lemma t4kk_rep_discA {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := A) η v) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val (secProjL δ h0 hmono 0 (i, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun q => discCut q * crd k (η (twoSpheres.discPt (A.center i) (A.ε i) q)) :=
  (hr.1 i k).trans (Eventually.of_forall fun q => discRep_const (fun _ => rfl) A i k η q)

variable (δs h0s hmonos δ h0 hmono) in
/-- **The disc pieces**: `φ ρ_{i'} η_b` on the disc `i` of `As` from the disc block `i'` of `A`. -/
theorem t4kk_out_disc (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (i : Fin As.nd)
    {ρ : C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯} (i' : Fin A.nd)
    (hρ : tsupport ρ ⊆ discSet (X := twoSpheres) (A.center i') (A.ε i')) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δs h0s hmonos n),
      (∀ n k, ValEqB n (T n k) (T 0 k)) ∧
      ∀ (η : Section E twoSpheres) (v : (blocks A δ h0 hmono) 0), IsRep (A := A) η v → ∀ k,
        (H.val (T 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p *
          (t4kkMulA φ b ρ (sphere3.discPt (As.center i) (As.ε i) p) *
            crd k (η (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)))) := by
  obtain ⟨b', z', hz⟩ := t4kk_exists_side (A.center i')
  by_cases hb : b' = b
  · subst hb
    obtain ⟨D, a, ha, haK, hD⟩ := t4kk_discPiece (z := As.center i) (As.ε_pos i).ne'
      (A.ε_pos i').ne' (t4kk_tsupport_mulA φ b' (by rw [hz] at hρ; exact hρ))
    refine ⟨fun n k => (D.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) ha haK
        (Neck.δ_nonneg δs h0s hmonos n)).comp (secProjL δ h0 hmono n (i', k)),
      fun n k => (valEq_op _ _ _).compB (t4kk_valEqB_secProjL n _), fun η v hr k => ?_⟩
    have hsrc : (H.val (secProjL δ h0 hmono 0 (i', k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun q => discCut q * crd k (η (t4kkι b' (sphere3.discPt z' (A.ε i') q))) :=
      (t4kk_rep_discA hr i' k).trans (Eventually.of_forall fun q => by
        simp only [hz, t4kk_discPt_side])
    refine (ChartChange.coeFn_op ha haK (Neck.δ_nonneg δs h0s hmonos 0) _).trans
      ((hD (fun y => crd k (η (t4kkι b' y))) _ hsrc).trans (Eventually.of_forall fun p => ?_))
    simp only [mul_assoc]
  · refine ⟨fun _ _ => 0, fun n k => t4kk_valEqB_zero n, fun η v _ k => ?_⟩
    refine (val_zero_ae (k := 3 + 0)).trans (Eventually.of_forall fun p => ?_)
    have h0 : ρ (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        t4kk_not_mem_discSet_side hb _ _ _ (by have h' := hρ h; rw [hz] at h'; exact h')
    have h0' : t4kkMulA φ b ρ (sphere3.discPt (As.center i) (As.ε i) p) = 0 := by
      change φ (sphere3.discPt (As.center i) (As.ε i) p) *
        ρ (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) = 0
      rw [h0, mul_zero]
    simp only [Pi.zero_apply]
    erw [h0']
    simp

variable (δs h0s hmonos δ h0 hmono) in
/-- **The neck pieces**: `φ χ_j (η_b - c_j)` on the disc `i` of `As` from the neck block `j`
of `A`. -/
theorem t4kk_out_neck (hA : IsStdNeck A) (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) (i : Fin As.nd) (j : Fin A.nn) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δs h0s hmonos n),
      (∀ n k, ValEqB n (T n k) (T 0 k)) ∧
      ∀ (η : Section E twoSpheres) (v : (blocks A δ h0 hmono) 0), IsRep (A := A) η v → ∀ k,
        (H.val (T 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p *
          (φ (sphere3.discPt (As.center i) (As.ε i) p) *
            chiSN (A.hol j) (A.s0 j) (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) *
            (crd k (η (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p))) -
              neckConst A j k η)) := by
  obtain ⟨b', hn, hh⟩ := t4kk_node_side hA j
  by_cases hb : b' = b
  · subst hb
    set κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := φ * t4kkχ (A.s0 j)
    have hκ : T4kkNeckSupp (A.s0 j) κ := t4kk_neckSupp hφ (A.s0 j)
    choose D c hc hcK hD using fun a : Fin 2 =>
      t4kk_discFromNeck (z := As.center i) (As.ε_pos i).ne' (A.s0 j) a hκ
    refine ⟨fun n k => ∑ a, ((D a).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc a) (hcK a)
        (Neck.δ_nonneg δs h0s hmonos n)).comp
          ((Neck.shH 0 (thetaN a)).comp (neckWL δ h0 hmono n (j, k))),
      fun n k => ValEqB.sum _ fun a =>
        (valEq_op _ _ _).compB ((valEq_shH _ _).compB (t4kk_valEqB_neckWL n _)),
      fun η v hr k => ?_⟩
    set F : S2 → ℝ := fun y => crd k (η (t4kkι b' y))
    set y : ℝ × ℝ → S2 := sphere3.discPt (As.center i) (As.ε i)
    have hsrc : ∀ a : Fin 2, (H.val (Neck.shH 0 (thetaN a) (neckWL δ h0 hmono 0 (j, k) v)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => Real.smoothTransition x.1 *
          (F (t4kkP (A.s0 j) (-thetaN a) x) - neckConst A j k η) := fun a => by
      refine (Neck.val_shH 0 (thetaN a) _).trans ?_
      have h2 := (Neck.measurePreserving_shT 0 (thetaN a)).quasiMeasurePreserving.ae_eq_comp
        ((hr.2 j k).2)
      refine h2.trans (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply]
      rw [neckRep_shT, hh, t4kk_polar_side, t4kkP_zero_shift]
    have h1 : ∀ a : Fin 2, (H.val ((D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
        (Neck.δ_nonneg δs h0s hmonos 0) (Neck.shH 0 (thetaN a) (neckWL δ h0 hmono 0 (j, k) v))) :
          ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * κ (y p) *
            tauAng a (t4kkW (As.center i) (As.ε i) p) * (F (y p) - neckConst A j k η) :=
      fun a => (ChartChange.coeFn_op (hc a) (hcK a) (Neck.δ_nonneg δs h0s hmonos 0) _).trans
        (hD a F _ _ (hsrc a))
    have e : (∑ a, ((D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
        (Neck.δ_nonneg δs h0s hmonos 0)).comp
          ((Neck.shH 0 (thetaN a)).comp (neckWL δ h0 hmono 0 (j, k)))) v =
        ∑ a, (D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
          (Neck.δ_nonneg δs h0s hmonos 0) (Neck.shH 0 (thetaN a)
            (neckWL δ h0 hmono 0 (j, k) v)) := by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
    rw [e]
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h1] with p hp1 hp2
    have hχ : chiSN (A.hol j) (A.s0 j) (t4kkι b' (y p)) = t4kkχ (A.s0 j) (y p) := by
      rw [hh]; exact t4kk_chiSN_same _ _ _
    rw [hp1, Finset.sum_congr rfl fun a _ => hp2 a, hχ]
    have e2 : ∀ a : Fin 2, discCut p * κ (y p) * tauAng a (t4kkW (As.center i) (As.ε i) p) *
        (F (y p) - neckConst A j k η) = tauAng a (t4kkW (As.center i) (As.ε i) p) *
          (discCut p * κ (y p) * (F (y p) - neckConst A j k η)) := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => e2 a, ← Finset.sum_mul, sum_tauW, one_mul]
    change discCut p * (φ (y p) * t4kkχ (A.s0 j) (y p)) * (F (y p) - neckConst A j k η) = _
    ring
  · refine ⟨fun _ _ => 0, fun n k => t4kk_valEqB_zero n, fun η v _ k => ?_⟩
    refine (val_zero_ae (k := 3 + 0)).trans (Eventually.of_forall fun p => ?_)
    have hχ : chiSN (A.hol j) (A.s0 j)
        (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) = 0 := by
      rw [hh]; exact t4kk_chiSN_other (Ne.symm hb) _ _
    simp [hχ]

/-- The coefficient `1 - Σ φ ρ_i ∘ ι_b` of the constant piece. -/
def t4kkG (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (b : Bool) {ι : Type} [Fintype ι]
    (ρ : ι → C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => 1 - ∑ i, t4kkMulA φ b (ρ i) y,
    contMDiff_const.sub (contMDiff_finsetSum fun i _ => (t4kkMulA φ b (ρ i)).contMDiff)⟩

lemma t4kkG_apply (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (b : Bool) {ι : Type} [Fintype ι]
    (ρ : ι → C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯) (y : S2) :
    t4kkG φ b ρ y = 1 - ∑ i, t4kkMulA φ b (ρ i) y := rfl

lemma t4kk_exists_neck_at (b : Bool) : ∃ j, A.node j = t4kkι b (pt 2) :=
  A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl _
    (by cases b; exacts [Sym2.mem_iff.2 (Or.inr rfl), Sym2.mem_iff.2 (Or.inl rfl)])

variable (δs h0s hmonos δ h0 hmono) in
/-- **The constant piece**: `(1 - Σ φ ρ_i ∘ ι_b) η_b(e₂)` on the disc `i` of `As`, from the
constant of a neck block of `A` at `ι_b(e₂)`. -/
theorem t4kk_out_const (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (ρ : Fin A.nd → C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯) (i : Fin As.nd) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δs h0s hmonos n),
      (∀ n k, ValEqB n (T n k) (T 0 k)) ∧
      ∀ (η : Section E twoSpheres) (v : (blocks A δ h0 hmono) 0), IsRep (A := A) η v → ∀ k,
        (H.val (T 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p *
          (t4kkG φ b ρ (sphere3.discPt (As.center i) (As.ε i) p) *
            crd k (η (t4kkι b (pt 2)))) := by
  obtain ⟨j₀, hj₀⟩ := t4kk_exists_neck_at (A := A) b
  set g : ℝ × ℝ → ℝ := fun p => discCut p * t4kkG φ b ρ (sphere3.discPt (As.center i) (As.ε i) p)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_discCut.mul (contDiff_comp_discPt sphere3_chartsOnto _ _ _)
  have hgK : tsupport g ⊆ closedDisc := (tsupport_mul_subset_left).trans tsupport_discCut
  refine ⟨fun n k => (neckCL δ h0 hmono n (j₀, k)).smulRight
      (toHdisc hg hgK (3 + n) (Neck.δ_nonneg δs h0s hmonos n)),
    fun n k => valEqB_smulRight (fun v => t4kk_neckCL_eq n _ v) (val_toHdisc_eq hg hgK),
    fun η v hr k => ?_⟩
  have hc : neckCL δ h0 hmono 0 (j₀, k) v = crd k (η (t4kkι b (pt 2))) := by
    have := (hr.2 j₀ k).1
    unfold neckConst at this
    rw [hj₀] at this
    exact this
  refine (val_smul_ae _ _).trans ?_
  filter_upwards [val_toHdisc hg hgK (3 + 0) (Neck.δ_nonneg δs h0s hmonos 0)] with p hp
  simp only [smul_eq_mul]
  rw [hp]
  erw [hc]
  simp only [g]
  ring

end Pieces

end GWMemoir
