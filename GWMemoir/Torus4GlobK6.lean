import GWMemoir.Torus4GlobK5

/-!
# The transfers between the nodal and the sphere atlas, VI: `T4kTransOut`, and the polyfold
structure without the transfer hypotheses

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56),
§3.1 (p. 66), §3.3, Theorems 1.6, 3.13 and 3.22.

* **`t4kk_transOut`**: `T4kTransOut` for every atlas of `twoSpheres` with the standard neck
  charts and the glueing charts: the pieces of `GWMemoir.Torus4GlobK5` summed over the
  partition `Σ ρ_i + Σ χ_j = 1`.
* **`t4kk_in`**, **`t4kk_out`**: the two transfers at every node `c j` (`T4gNode.hA`,
  `T4gNode.hG`).
* **`t4kk_nodeSmSc`**: `T4gNodeSmSc` at every node, with no hypothesis.
* **`memoir_polyfold_structure_torus4_glob_kk`**: `memoir_polyfold_structure_torus4_glob_k`
  without the transfer hypotheses.
* **`memoir_polyfold_structure_torus4_glob_fam_kk`**: for a common-atlas family `t4zFam c₀ qs`,
  the polyfold structure on `Z_{0,4}(T^{2n})` in class `0`, with no hypothesis.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. `T4kTransOut` -/

section TransOut

/-- The identity behind the sum of the pieces. -/
lemma t4kk_alg {ι κ : Type} [Fintype ι] [Fintype κ] {d φ F C g : ℝ} {m r : ι → ℝ}
    {χ c : κ → ℝ} (hm : ∀ i, m i = φ * r i) (hsum : ∑ i, r i + ∑ j, χ j = 1)
    (hg : g = 1 - ∑ i, m i) (hχ : ∀ j, χ j * (F - c j) = χ j * (F - C)) :
    ∑ i, d * (m i * F) + ∑ j, d * (φ * χ j * (F - c j)) + d * (g * C) =
      d * (φ * F + (1 - φ) * C) := by
  have h1 : ∑ i, d * (m i * F) = d * F * φ * ∑ i, r i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hm]; ring
  have h2 : ∑ j, d * (φ * χ j * (F - c j)) = d * φ * (F - C) * ∑ j, χ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (d * φ) * hχ j
  have h3 : g = 1 - φ * ∑ i, r i := by
    rw [hg, Finset.mul_sum]; simp only [hm]
  rw [h1, h2, h3]
  linear_combination (d * φ * (F - C)) * hsum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}
variable {c0 : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)} {δ : ℕ → ℝ}
  {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma t4kk_chi_const (hA : IsStdNeck A) (b : Bool) (η : Section E twoSpheres)
    (k : Fin (Module.finrank ℝ E)) (y : S2) (j : Fin A.nn) :
    chiSN (A.hol j) (A.s0 j) (t4kkι b y) * (crd k (η (t4kkι b y)) - neckConst A j k η) =
      chiSN (A.hol j) (A.s0 j) (t4kkι b y) *
        (crd k (η (t4kkι b y)) - crd k (η (t4kkι b (pt 2)))) := by
  obtain ⟨b', hn, hh⟩ := t4kk_node_side hA j
  by_cases hb : b' = b
  · subst hb
    unfold neckConst
    rw [hn]
  · have hχ : chiSN (A.hol j) (A.s0 j) (t4kkι b y) = 0 := by
      rw [hh]; exact t4kk_chiSN_other (Ne.symm hb) _ _
    rw [hχ, zero_mul, zero_mul]

variable (As δs h0s hmonos A δ h0 hmono) in
/-- **The transfer to the sphere atlas, on one sphere**: for `φ` smooth and vanishing near `e₂`,
an sc-operator from the blocks of an atlas of `twoSpheres` with the standard neck charts and the
glueing charts to the blocks of an atlas of `sphere3`, mapping the representatives of `η` to those
of `φ η_b + (1 - φ) η_b(e₂)`. -/
theorem t4kk_transOut_side (hA : IsStdNeck A) (hG : GlueCharts A) (b : Bool)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) :
    ∃ G : ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
      ∀ (η : Section E twoSpheres) (v : (blocks A δ h0 hmono) 0), IsRep (A := A) η v →
        IsRep (A := As) (fun y => φ y • η (t4kkι b y) + (1 - φ y) • η (t4kkι b (pt 2)))
          (G 0 v) := by
  have : IsEmpty (Fin As.nn) := isEmpty_neck_of_nodes_empty rfl As
  obtain ⟨ρ, hρ, hsum⟩ := exists_rho_neck hG twoSpheres_chartsOnto
  choose T1 hT1 hT1r using fun (i : Fin As.nd) (i' : Fin A.nd) =>
    t4kk_out_disc δs h0s hmonos δ h0 hmono (A := A) b φ i i' (hρ i')
  choose T2 hT2 hT2r using fun (i : Fin As.nd) (j : Fin A.nn) =>
    t4kk_out_neck δs h0s hmonos δ h0 hmono hA b φ hφ i j
  choose T3 hT3 hT3r using fun (i : Fin As.nd) =>
    t4kk_out_const δs h0s hmonos δ h0 hmono (A := A) b φ ρ i
  obtain ⟨G, hGr⟩ := t4kk_assemble δ h0 hmono δs h0s hmonos (B := A) (A := As)
    (fun n ik => ∑ i', T1 ik.1 i' n ik.2 + ∑ j, T2 ik.1 j n ik.2 + T3 ik.1 n ik.2)
    (fun n ik => ((ValEqB.sum _ fun i' => hT1 ik.1 i' n ik.2).add
      (ValEqB.sum _ fun j => hT2 ik.1 j n ik.2)).add (hT3 ik.1 n ik.2))
    (fun _ jk => isEmptyElim jk.1) (fun _ jk => isEmptyElim jk.1)
    (fun _ jk => isEmptyElim jk.1) (fun _ jk => isEmptyElim jk.1)
  refine ⟨G, fun η v hr => ⟨fun i k => ?_, fun j => isEmptyElim j⟩⟩
  change (H.val ((G 0 v).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [(hGr v).1 (i, k)]
  have e : (∑ i', T1 i i' 0 k + ∑ j, T2 i j 0 k + T3 i 0 k) v =
      (∑ i', T1 i i' 0 k v + ∑ j, T2 i j 0 k v) + T3 i 0 k v := by
    simp only [_root_.add_apply, _root_.sum_apply]
  rw [e]
  filter_upwards [val_add_ae (∑ i', T1 i i' 0 k v + ∑ j, T2 i j 0 k v) (T3 i 0 k v),
    val_add_ae (∑ i', T1 i i' 0 k v) (∑ j, T2 i j 0 k v), coeFn_sumH _ _, coeFn_sumH _ _,
    ae_all_iff.2 fun i' => hT1r i i' η v hr k, ae_all_iff.2 fun j => hT2r i j η v hr k,
    hT3r i η v hr k] with p hp1 hp2 hp3 hp4 hp5 hp6 hp7
  rw [hp1, hp2, hp3, hp4, Finset.sum_congr rfl fun i' _ => hp5 i',
    Finset.sum_congr rfl fun j _ => hp6 j, hp7, discRep_const (fun _ => rfl)]
  simp only [map_add, map_smul, smul_eq_mul]
  exact t4kk_alg (fun _ => rfl) (hsum _) rfl
    (t4kk_chi_const hA b η k (sphere3.discPt (As.center i) (As.ε i) p))

/-- **`T4kTransOut`** for every atlas of `twoSpheres` with the standard neck charts and the
glueing charts. -/
theorem t4kk_transOut (hA : IsStdNeck A) (hG : GlueCharts A) :
    T4kTransOut As δs h0s hmonos A δ h0 hmono := by
  intro φ hφ
  obtain ⟨G₁, hG₁⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG true φ hφ
  obtain ⟨G₂, hG₂⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG false φ hφ
  exact ⟨G₁, G₂, fun η v hr _ => ⟨hG₁ η v hr, hG₂ η v hr⟩⟩

end TransOut

/-! ## 2. The chart map and the polyfold structure -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ}

/-- **The transfer to the nodal atlas at every node.** -/
theorem t4kk_in (c : Fin N → T4gNode L) (j : Fin N) : T4kIn As δs h0s hmonos c j :=
  t4kk_transIn (c j).hA

/-- **The transfer to the sphere atlas at every node.** -/
theorem t4kk_out (c : Fin N → T4gNode L) (j : Fin N) : T4kOut As δs h0s hmonos c j :=
  t4kk_transOut (c j).hA (c j).hG

/-- **The chart map `T4gNodeSmSc` at every node.** -/
theorem t4kk_nodeSmSc (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
    (c : Fin N → T4gNode L) (j : Fin N) : T4gNodeSmSc L hsq As δs h0s hmonos c j :=
  t4k_nodeSmSc hskew (t4kk_in c j) (t4kk_out c j)

end Node

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

variable {L hsq As δs h0s hmonos c}

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`**:
`memoir_polyfold_structure_torus4_glob_k` without the transfer hypotheses. -/
theorem memoir_polyfold_structure_torus4_glob_kk
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j')
    (P : ∀ s j, T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_k hskew (fun j => t4kk_in c j) (fun j => t4kk_out c j) HS P

end Chart

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L} {qs : Fin N → TorusQ L}

local notation "CC" => t4zFam L c₀ qs

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0` for a common-atlas family, with no
hypothesis**: `memoir_polyfold_structure_torus4_glob_fam_k` with the two transfers from
`t4kk_in`, `t4kk_out`. -/
theorem memoir_polyfold_structure_torus4_glob_fam_kk :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos CC s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos CC).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
        (t4z_hL_of_charts (fun s j => (H s j).chart))) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos CC)
          (t4z_hL_of_charts (fun s j => (H s j).chart)))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos CC)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_fam_k (fun j => t4kk_in CC j) (fun j => t4kk_out CC j)

end Fam

end GWMemoir
