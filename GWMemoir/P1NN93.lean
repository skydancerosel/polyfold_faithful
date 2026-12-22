import GWMemoir.P1NN92
import GWMemoir.P1NN29

/-!
# Two ghost-bubble charts of one stratum: the ghost-sphere part with a moving domain map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56),
Prop 4.12 and Thm 5.7 (the composition with smooth functions) and Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a ≠ 0` the transition moves the ghost sphere by a Möbius map `M_{q(κ)}` close to the identity
(over `a = 0` it is the identity, `GWMemoir.P1NN29`), and the target change is `η' = G(η ∘ M)`
with `G` smooth on `ℝ²`.  Away from the node this is an sc-smooth map of the parameter and the old
section:

* **`p1ng1_ghost`**: on a general input space `S` with sc-smooth `κ_f : S → Pa`,
  `σ : S → E_{u₀}`, near every `s₀` with `κ_f(s₀) ∈ Λ` an sc-smooth `W` into the blocks of
  `p1NAtlas` representing `0 ⊔ χ η'` for `η'(y) = G(η_{σ s}(inr (M y)))` on the support of `χ`;
* `p1ng1_ghost_witness`: the hypotheses hold for the constant family `p1Std` and `G = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

section Ghost

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cg : Pa → p1Conf3}
  (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {H : ℝ} (hH : H < 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

set_option maxHeartbeats 1600000 in
include hG h1 As hΛ hcg hH in
/-- **The ghost-sphere part of the new section.**  Let `κ_f : S → Pa` and `σ : S → E_{u₀}` be
sc-smooth on an open `U ∋ s₀`, `κ_f` continuous there, `κ_f s₀ ∈ Λ`, and `G` smooth on `ℝ²`.
Then there are an open `V`, `s₀ ∈ V ⊆ U`, and an sc-smooth `W` on `V` into the blocks of
`p1NAtlas` such that for every `s ∈ V`: `κ_f s ∈ Λ`, and `W(s)` represents `0 ⊔ χ η'` for every
`η'` with `η'(y) = G(η_{σ s}(inr (M y)))`, `M = M_{q(κ_f s)}`, on the support of `χ`, where the
height of `M y` is `≤ H`. -/
theorem p1ng1_ghost {S : ScBanach} {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U) (hκ₀ : κf s₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ W : S 0 → (blocks (p1NAtlas A hA) δ h0 hmono) 0, IsScSmooth V W ∧
        ∀ s ∈ V, κf s ∈ Λ ∧
          ∀ η' : S2 → E2, (∀ y, χ y ≠ 0 → p1nsHt (p1nf4Mu cg (κf s) y) ≤ H ∧
              η' y = Gf (p1NEta hA δ h0 hmono hD (σ s) (Sum.inr (p1nf4Mu cg (κf s) y)))) →
            IsRep (A := p1NAtlas A hA) (t4kkExt false (fun y => χ y • η' y)) (W s) := by
  obtain ⟨X, hX⟩ := p1nn_ghost_inputs hA hG δ h0 hmono As h1 (p1ng1Phi H) (p1ng1Phi_near hH)
  obtain ⟨B, hBo, hB₀, hBΛ, Uf, hUf, hUr⟩ := p1nf4_exists_muFam hΛ hcg (p1nsCst E3 As) δ h0
    hmono hκ₀
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) false χ hχ
  -- the moved section
  set F : Pa → ScOperator EU (blocks (p1nsCst E3 As) δ h0 hmono) := fun κ =>
    (Uf κ).comp (X.comp (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp)
  have hFs : IsScSmooth (famDom EU B) (famMap F) := fun n =>
    (Neck.IsScFam.comp hBo (hUf n) (isScFam_const n B _)).isSck hBo
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp_on hA δ h0 hmono hD hBo hFs hUo hκc hκs hσs
  set V : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B} with hV
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  set Y : S 0 → (blocks (p1nsCst E3 As) δ h0 hmono) 0 := fun s =>
    famMap F ((κf s : (ScBanach.const Pa) 0), σ s) with hY
  let In : S 0 → (p1nsX 1 As δ h0 hmono) 0 := fun s => ((1 : Fin 1 → ℝ), (Y s, (0, 0)))
  have hIn : IsScSmooth (F := p1nsX 1 As δ h0 hmono) V In := by
    have e1 : IsScSmooth (F := ScBanach.const (Fin 1 → ℝ)) V fun _ => (1 : Fin 1 → ℝ) :=
      isScSmooth_const_of_mem_smooth hVd
        ((ScScale.mem_smooth_iff _).2 fun m => ⟨1, ScBanach.const_toBase _ m 1⟩)
    have e3 : IsScSmooth (F := (blocks (p1nsCst E3 As) δ h0 hmono).prod
        (blocks (p1nsCst E3 As) δ h0 hmono)) V fun _ => 0 :=
      isScSmooth_const_of_mem_smooth hVd (Submodule.zero_mem _)
    exact e1.scPair hVd (IsScSmooth.scPair hVd hVs e3)
  have hsb := IsScSmooth.comp hVd (isScDomain_univ _)
    (isScSmooth_p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) isOpen_univ) hIn (mapsTo_univ _ _)
  set M := (p1nseMt hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero).comp T with hM
  refine ⟨V, hVo, ⟨hs₀, hB₀⟩, fun s hs => hs.1,
    fun s => M 0 (p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) 0 (In s)),
    IsScSmooth.comp hVd (isScDomain_univ _) (M.isScSmooth (isScDomain_univ _)) hsb
      (mapsTo_univ _ _), fun s hs => ⟨hBΛ hs.2, fun η' hη' => ?_⟩⟩
  set η := p1NEta hA δ h0 hmono hD (σ s) with hη
  set ξ : S2 → E2 := fun y => p1ng1Phi H y • η (Sum.inr y) +
    (1 - p1ng1Phi H y) • η (Sum.inr (pt 2)) with hξ
  have hv : IsRep (A := p1NAtlas A hA) η (σ s).1 := (p1NEta_spec hA δ h0 hmono hD (σ s)).2.2.1
  have hr1 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (ξ (p1nf4Mu cg (κf s) y))) (In s).2.1 :=
    hUr (κf s) hs.2 _ _ (hX η _ hv)
  have hr2 := p1nn_ghSB_isRep GB δ h0 hmono hGf (ξ := fun y => ξ (p1nf4Mu cg (κf s) y))
    (X := In s) rfl hr1
  have hr3 := hT (fun y => Gf (ξ (p1nf4Mu cg (κf s) y))) _ hr2
  have hr4 := p1nseMt_isRep hA δ h0 hmono contMDiff_p1nnTh p1nnTh_zero h1 p1nnTh_one hr3
  refine p1ns_isRep_congr ?_ hr4
  funext w
  rcases w with y | y
  · change p1nnTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (0 : E2) = 0
    rw [map_zero, smul_zero]
  · change χ y • Gf (ξ (p1nf4Mu cg (κf s) y)) = χ y • η' y
    by_cases hy : χ y = 0
    · rw [hy, zero_smul, zero_smul]
    · obtain ⟨hht, he⟩ := hη' y hy
      have e : ξ (p1nf4Mu cg (κf s) y) = η (Sum.inr (p1nf4Mu cg (κf s) y)) := by
        rw [hξ]
        simp only [p1ng1Phi_eq_one hH hht, one_smul, sub_self, zero_smul, add_zero]
      rw [e, he]

end Ghost

/-! ## Witness -/

/-- **Witness**: the constant family `p1Std` is smooth on `univ` with `M = id`, `G = id` is
smooth, and the cut-off `p1nnChiW` vanishes near `e₂` with moved height `≤ p1nnH1 < 1` on its
support. -/
theorem p1ng1_ghost_witness :
    (∀ κ ∈ (univ : Set Pa), ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun _ : Pa => p1Std) κ) ∧
      ContDiff ℝ ∞ (id : E2 → E2) ∧ p1nnH1 < 1 ∧ (∀ᶠ y in 𝓝 (pt 2), p1nnChiW y = 0) ∧
      ∀ (κ : Pa) (y : S2), p1nnChiW y ≠ 0 →
        p1nsHt (p1nf4Mu (fun _ : Pa => p1Std) κ y) ≤ p1nnH1 := by
  refine ⟨fun _ _ => contMDiffAt_const, contDiff_id, p1nnH1_lt_one, ?_, fun κ y hy => ?_⟩
  · exact (p1nf4_chiW_witness (cf := fun _ : Pa => p1Std) (κ := 0) rfl).1
  · exact ((p1nf4_chiW_witness (cf := fun _ : Pa => p1Std) (κ := κ) rfl).2.2 y hy).2

end GWMemoir
