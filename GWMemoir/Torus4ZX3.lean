import GWMemoir.Torus4ZX2

/-!
# The transfer of forms from the two spheres to the sphere, III: the neck pieces and one side

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

* `zx_out_neck`: the neck pieces `φ χ_j(ι_b ·) ν_b` on a disc of `As` from the neck blocks `j` of
  an atlas `A` of `twoSpheres` with the standard neck charts and the glueing charts, on the two
  angular pieces, for a form anti-linear off the nodes (`GWMemoir.Torus4ZX2.zx_neck_pt`);
* **`zx_transOut_side`**: with the partition `Σ ρ_i + Σ χ_j = 1` of
  `GWMemoir.GlueDataNodes.exists_rho_neck`, the disc pieces of `GWMemoir.Torus4ZX1` and the neck
  pieces assemble into an sc-operator from the fibre blocks of `A` to those of `As`, mapping the
  representatives of an anti-linear `ν` to those of `φ ν_b`.  No constant piece occurs for forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (δs h0s hmonos δ h0 hmono) in
/-- **The neck pieces**: `φ χ_j(ι_b ·) ν_b` on the disc `i` of `As` from the neck blocks `j` of
`A`, for `ν` anti-linear off the nodes. -/
theorem zx_out_neck (J : AlmostComplexStructure E E) (hA : IsStdNeck A) (hG : GlueCharts A)
    (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0)
    (i : Fin As.nd) (j : Fin A.nn) :
    ∃ T : ∀ n, Fin 2 → Fin (Module.finrank ℝ E) →
        (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δs h0s hmonos n),
      (∀ n d k, ValEqF n (T n d k) (T 0 d k)) ∧
      ∀ (ν : Form E twoSpheres) (w : (fibreBlocks A δ h0 hmono) 0),
        IsAntiOff J twoSpheres (fun _ => c0) ν → IsFormRep (A := A) ν w → ∀ d k,
          (H.val (T 0 d k w) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
            (φ (sphere3.discPt (As.center i) (As.ε i) p) * chiSN (A.hol j) (A.s0 j)
              (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p))) *
              formDiscRep As i d k (zwSide (t4kkι b) ν) p := by
  obtain ⟨b', hn, hh⟩ := t4kk_node_side hA j
  by_cases hb : b' = b
  · subst hb
    set κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := φ * t4kkχ (A.s0 j)
    have hκ : T4kkNeckSupp (A.s0 j) κ := t4kk_neckSupp hφ (A.s0 j)
    choose D hDK hDψ using fun a : Fin 2 =>
      t4kk_exists_Dn (z := As.center i) (As.ε_pos i).ne' (a := a) hκ
    have hc : ∀ a d k l, ContDiff ℝ ∞ (zxCn (J.J c0) (As.center i) (As.ε i) (A.s0 j) a κ d k l) :=
      fun a d k l => zx_contDiff_Cn _ κ hκ d k l
    have hs : ∀ a d k l, tsupport (zxCn (J.J c0) (As.center i) (As.ε i) (A.s0 j) a κ d k l) ⊆
        (D a).K := fun a d k l => by rw [hDK a]; exact zx_tsupport_Cn _ hκ d k l
    refine ⟨fun n d k => ∑ a, ∑ l, ((D a).op (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (hc a d k l) (hs a d k l) (Neck.δ_nonneg δs h0s hmonos n)).comp
          ((Neck.shH (-A.s0 j) (thetaN a)).comp
            ((ContinuousLinearMap.proj (j, l)).comp (ContinuousLinearMap.snd ℝ _ _))),
      fun n d k => ValEqF.sum _ fun a => ValEqF.sum _ fun l =>
        (valEq_op _ _ _).compF ((valEq_shH _ _).compF (valEqF_projSnd δ h0 hmono n _)),
      fun ν w hν hr d k => ?_⟩
    have hν' : ∀ x : ℝ × ℝ, ν (twoSpheres.polar (A.hol j) x) ∈
        twoSpheres.antiLinearForms J c0 (twoSpheres.polar (A.hol j) x) := fun x =>
      hν _ (zx_polar_off hh x)
    have hsrc : ∀ a l, (H.val (Neck.shH (-A.s0 j) (thetaN a) (w.2 (j, l))) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => formNeckRep A j l ν (Neck.shT (-A.s0 j) (thetaN a) x) :=
      fun a l => (Neck.val_shH _ _ _).trans
        ((Neck.measurePreserving_shT _ _).quasiMeasurePreserving.ae_eq_comp (hr.2 j l))
    have h1 : ∀ a l, (H.val ((D a).op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a d k l)
        (hs a d k l) (Neck.δ_nonneg δs h0s hmonos 0)
          (Neck.shH (-A.s0 j) (thetaN a) (w.2 (j, l)))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
        zxCn (J.J c0) (As.center i) (As.ε i) (A.s0 j) a κ d k l p *
          formNeckRep A j l ν (Neck.shT (-A.s0 j) (thetaN a) ((D a).ψ p)) := fun a l =>
      (ChartChange.coeFn_op (hc a d k l) (hs a d k l) (Neck.δ_nonneg δs h0s hmonos 0) _).trans
        ((D a).comp_congr (hs a d k l) (hsrc a l))
    have e : (∑ a, ∑ l, ((D a).op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (hc a d k l) (hs a d k l) (Neck.δ_nonneg δs h0s hmonos 0)).comp
          ((Neck.shH (-A.s0 j) (thetaN a)).comp
            ((ContinuousLinearMap.proj (j, l)).comp (ContinuousLinearMap.snd ℝ _ _))) :
          (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H (2 + 0) (Neck.δ_nonneg δs h0s hmonos 0)) w =
        ∑ a, ∑ l, (D a).op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a d k l) (hs a d k l)
          (Neck.δ_nonneg δs h0s hmonos 0) (Neck.shH (-A.s0 j) (thetaN a) (w.2 (j, l))) := by
      simp only [_root_.sum_apply]
      rfl
    beta_reduce
    rw [e]
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 fun a : Fin 2 => coeFn_sumH (k := 2 + 0)
        (hd := Neck.δ_nonneg δs h0s hmonos 0) Finset.univ fun l =>
          (D a).op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a d k l) (hs a d k l)
            (Neck.δ_nonneg δs h0s hmonos 0) (Neck.shH (-A.s0 j) (thetaN a) (w.2 (j, l))),
      ae_all_iff.2 fun a => ae_all_iff.2 fun l => h1 a l] with p hp1 hp2 hp3
    rw [hp1, Finset.sum_congr rfl fun a _ => hp2 a]
    simp only [hp3]
    rw [Finset.sum_congr rfl fun a _ => zx_neck_pt hG J hh (As.ε_pos i).ne' a hκ (hDK a)
      (hDψ a) d k hν' p]
    set y := sphere3.discPt (As.center i) (As.ε i) p
    have e2 : ∀ a : Fin 2, discCut p * κ y * tauAng a (t4kkW (As.center i) (As.ε i) p) *
        crd k (formAt (X := twoSpheres) (fun _ => c0) (t4kkι b' (As.center i)) ν
          (twoSpheres.discPt (t4kkι b' (As.center i)) (As.ε i) p) (EuclideanSpace.single d 1)) =
        tauAng a (t4kkW (As.center i) (As.ε i) p) * (discCut p * κ y *
          crd k (formAt (X := twoSpheres) (fun _ => c0) (t4kkι b' (As.center i)) ν
            (twoSpheres.discPt (t4kkι b' (As.center i)) (As.ε i) p)
              (EuclideanSpace.single d 1))) := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => e2 a, ← Finset.sum_mul, sum_tauW, one_mul]
    erw [t4kk_discPt_side, zx_formAt_side b' c0 q']
    have hχ : chiSN (A.hol j) (A.s0 j) (t4kkι b' y) = t4kkχ (A.s0 j) y := by
      rw [hh]; exact t4kk_chiSN_same _ _ _
    rw [hχ, formDiscRep]
    change discCut p * (φ y * t4kkχ (A.s0 j) y) * _ = _
    ring
  · refine ⟨fun _ _ _ => 0, fun n d k v => by
      rw [_root_.zero_apply, _root_.zero_apply, map_zero, map_zero],
      fun ν w _ _ d k => ?_⟩
    refine (val_zero_ae (k := 2 + 0)).trans (Eventually.of_forall fun p => ?_)
    have hχ : chiSN (A.hol j) (A.s0 j)
        (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) = 0 := by
      rw [hh]; exact t4kk_chiSN_other (Ne.symm hb) _ _
    simp [hχ]

end Neck

/-! ## The transfer on one side -/

section Side

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
variable {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The transfer of forms to the sphere atlas, on one sphere**: for `φ` smooth and vanishing
near `e₂`, an sc-operator from the fibre blocks of an atlas of `twoSpheres` with the standard
neck charts and the glueing charts to the fibre blocks of an atlas of `sphere3`, mapping the
representatives of a form `ν` anti-linear off the nodes to those of `φ ν_b`. -/
theorem zx_transOut_side (J : AlmostComplexStructure E E) (hA : IsStdNeck A) (hG : GlueCharts A)
    (b : Bool) (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) :
    ∃ G : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks As δs h0s hmonos),
      ∀ (ν : Form E twoSpheres) (w : (fibreBlocks A δ h0 hmono) 0),
        IsAntiOff J twoSpheres (fun _ => c0) ν → IsFormRep (A := A) ν w →
          IsFormRep (A := As) (zwMul φ (zwSide (t4kkι b) ν)) (G 0 w) := by
  have hE : IsEmpty (Fin As.nn) := isEmpty_neck_of_nodes_empty rfl As
  obtain ⟨ρ, hρ, hsum⟩ := exists_rho_neck hG twoSpheres_chartsOnto
  choose T1 hT1 hT1r using fun (i : Fin As.nd) (i' : Fin A.nd) =>
    zx_out_disc δs h0s hmonos δ h0 hmono (A := A) b φ i i' (hρ i')
  choose T2 hT2 hT2r using fun (i : Fin As.nd) (j : Fin A.nn) =>
    zx_out_neck δs h0s hmonos δ h0 hmono J hA hG b φ hφ i j
  obtain ⟨G, hGr⟩ := zx_assembleF hE
    (fun n o => ∑ i', T1 o.1 i' n o.2.1 o.2.2 + ∑ j, T2 o.1 j n o.2.1 o.2.2)
    (fun n o => (ValEqF.sum _ fun i' => hT1 o.1 i' n o.2.1 o.2.2).add
      (ValEqF.sum _ fun j => hT2 o.1 j n o.2.1 o.2.2))
  refine ⟨G, fun ν w hν hr => ⟨fun i d k => ?_, fun j => isEmptyElim j⟩⟩
  change (H.val ((G 0 w).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [hGr w (i, d, k)]
  have e : (∑ i', T1 i i' 0 d k + ∑ j, T2 i j 0 d k) w =
      ∑ i', T1 i i' 0 d k w + ∑ j, T2 i j 0 d k w := by
    simp only [_root_.add_apply, _root_.sum_apply]
  rw [e]
  filter_upwards [val_add_ae (∑ i', T1 i i' 0 d k w) (∑ j, T2 i j 0 d k w), coeFn_sumH _ _,
    coeFn_sumH _ _, ae_all_iff.2 fun i' => hT1r i i' ν w hr d k,
    ae_all_iff.2 fun j => hT2r i j ν w hν hr d k] with p hp1 hp2 hp3 hp4 hp5
  rw [hp1, hp2, hp3, Finset.sum_congr rfl fun i' _ => hp4 i',
    Finset.sum_congr rfl fun j _ => hp5 j]
  have hz := formDiscRep_zwMul As i d k (φ : sphere3.S → ℝ) (zwSide (t4kkι b) ν) p
  refine Eq.trans ?_ hz.symm
  have hm : ∀ i', t4kkMulA φ b (ρ i') (sphere3.discPt (As.center i) (As.ε i) p) *
      formDiscRep As i d k (zwSide (t4kkι b) ν) p =
      φ (sphere3.discPt (As.center i) (As.ε i) p) * formDiscRep As i d k (zwSide (t4kkι b) ν) p *
        ρ i' (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) := fun i' => by
    change (φ (sphere3.discPt (As.center i) (As.ε i) p) *
      ρ i' (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p))) *
        formDiscRep As i d k (zwSide (t4kkι b) ν) p = _
    ring
  have hc : ∀ j, φ (sphere3.discPt (As.center i) (As.ε i) p) * chiSN (A.hol j) (A.s0 j)
      (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) *
      formDiscRep As i d k (zwSide (t4kkι b) ν) p =
      φ (sphere3.discPt (As.center i) (As.ε i) p) * formDiscRep As i d k (zwSide (t4kkι b) ν) p *
        chiSN (A.hol j) (A.s0 j) (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p)) :=
    fun j => by ring
  rw [Finset.sum_congr rfl fun i' _ => hm i', Finset.sum_congr rfl fun j _ => hc j,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination (φ (sphere3.discPt (As.center i) (As.ε i) p) *
    formDiscRep As i d k (zwSide (t4kkι b) ν) p) *
      hsum (t4kkι b (sphere3.discPt (As.center i) (As.ε i) p))

end Side

end GWMemoir
