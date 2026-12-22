import GWMemoir.P1NN95
import GWMemoir.P1MXa8

/-!
# The new section away from the node for two atlases

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

The statements of `GWMemoir.P1NN92`, `P1NN93`, `P1NN95` with the old section represented in an atlas
`A` of `twoSpheres` and the new one in an atlas `B`: the charts of different types (a one-node
chart and a node of a corner chart) have different atlases.

* **`p1mx_main`**: the main-sphere part; **`p1mx_ghost`**: the ghost-sphere part;
* **`p1mx_far`**: on a general input space `S` with sc-smooth `κ_f : S → Pa`, `σ : S → E_{u₀}(A)`,
  near `s₀` an sc-smooth `T : S → E_{u₀}(B)` with
  `η_{T(s)} = χ ex_y⁻¹(g(ex η(M y))) ⊔ χ G(η(inr (M' y)))`.

The hypotheses are those of `GWMemoir.p1ng1_far`, with the joint witness
`GWMemoir.p1ng1_far_witness`.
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

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (h1B : ∀ j, B.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

section Main

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) {H : ℝ} (hH : H < 1) (hH4 : 4 / 5 ≤ H)

include hG h1 h1B As δs h0s hmonos hΛ hcf hH hH4 in
/-- **The main-sphere part of the new section near a base point.**  Let `κ_f : S → Pa` and
`σ : S → E_{u₀}` be continuous and sc-smooth on an open `U ∋ s₀`, `κ_f s₀ ∈ Λ`, with margin
`≥ 4m` at `s₀`.  Then there are an open `V`, `s₀ ∈ V ⊆ U`, and an sc-smooth `W` on `V` into the
blocks of `p1NAtlas` such that for every `s ∈ V`: `κ_f s ∈ Λ`, the margin at `s` is `≥ 2m`, and
`W(s)` represents `χ η'(inl ·) ⊔ 0` for every `η'` with
`η'(inl y) = ex_y⁻¹(g(ex_{M y} η_{σ s}(inl (M y))))`, `M = M_{p(κ_f s)}`, on the support of `χ`,
where the height of `M y` is `≤ H`. -/
theorem p1mx_main {S : ScBanach} (GB : GlueData (p1nsCst E3 As)) {gf : S2 → S2}
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσc : ContinuousOn σ U) (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    (hκ₀ : κf s₀ ∈ Λ)
    (hmar : ∀ y : S2, 4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s₀, σ s₀) y)) : S2) : E3))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ W : S 0 → (blocks (p1NAtlas B hB) δ h0 hmono) 0, IsScSmooth V W ∧
        ∀ s ∈ V, κf s ∈ Λ ∧
          (∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
            ((gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s, σ s) y)) : S2) : E3)) ∧
          ∀ η' : S2 → E2, (∀ y, χ y ≠ 0 → p1nsHt (p1nf4Mu cf (κf s) y) ≤ H ∧
              η' y = p1NLocInv y (gf (p1NLoc.ex ⟨p1nf4Mu cf (κf s) y,
                p1NEta hA δ h0 hmono hD (σ s) (Sum.inl (p1nf4Mu cf (κf s) y))⟩))) →
            IsRep (A := p1NAtlas B hB) (p1nseF0 (fun y => χ y • η' y)) (W s) := by
  have hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 => p1nf4Mu cf q.1 q.2) (κ, y) :=
    fun κ hκ y => contMDiffAt_p1nf4Mu hcf hκ y
  obtain ⟨B', hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1ng1_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s
    hmonos hΛ hcf hH hκ₀
  -- the bump of the parameter
  have hUo' : IsOpen ((p1nf4Enc (Pa := Pa)) '' B') :=
    (p1nf4Enc (Pa := Pa)).toHomeomorph.isOpenMap B' hBo
  obtain ⟨ρ, hρ, hρs, hρ1⟩ := p1ng1_exists_bump hUo' (mem_image_of_mem _ hB₀)
  have hρΛ : tsupport ρ ⊆ p1nf4LamU Λ := fun l hl => by
    obtain ⟨κ, hκ, rfl⟩ := hρs hl
    change (p1nf4Enc (Pa := Pa)).symm (p1nf4Enc (Pa := Pa) κ) ∈ Λ
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hBΛ hκ
  set g := p1nf4Coef (N := fun κ y => p1nf4Mu cf κ y) As hNf hg hρ hρΛ hm
  have hd := isScDomain_famDom (X := EU) hBo
  have hSX : IsScSmooth (famDom EU B') (fun q => p1nsSB GB δs h0s hmonos g 0 (X q)) :=
    IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_p1nsSB GB δs h0s hmonos g isOpen_univ)
      hXs (mapsTo_univ _ _)
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp_on hA δ h0 hmono hD hBo hSX hUo hκc hκs hσs
  set V₀ : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B'} with hV₀
  have hWs := isScSmooth_p1nnMain hB δ h0 hmono As δs h0s hmonos χ hχ hVo hVs
  -- the open conditions at `s₀`
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hσat : ContinuousAt σ s₀ := hσc.continuousAt (hUo.mem_nhds hs₀)
  have hι : ContinuousAt (fun s : S 0 =>
      ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0)) s₀ := hκat.prodMk hσat
  have e1 : ∀ᶠ s in 𝓝 s₀, ∀ y : S2, 2 * m ≤ p1nf4IP cf gf (κf s, y,
      p1nf4Aq hA δ h0 hmono hD cf (κf s, σ s) y,
      p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) (κf s, σ s) y) :=
    hι.eventually (p1ng1_near_base hA δ h0 hmono hD hH hH4 hcf hg.continuous hBo hBΛ
      ((hXs 0).continuousOn_base) (fun q hq => (hXr q hq).2)
      (q₁ := ((κf s₀, σ s₀) : ((ScBanach.const Pa).prod EU) 0)) hB₀ hm hmar)
  have e2 : ∀ᶠ s in 𝓝 s₀, ρ (p1nf4Enc (κf s)) = 1 :=
    ((p1nf4Enc (Pa := Pa)).continuous.continuousAt.comp hκat).eventually hρ1
  have e3 : ∀ᶠ s in 𝓝 s₀, s ∈ V₀ := hVo.mem_nhds ⟨hs₀, hB₀⟩
  obtain ⟨V, hVsub, hVo', hs₀V⟩ := _root_.mem_nhds_iff.1 ((e1.and (e2.and e3)))
  refine ⟨V, hVo', hs₀V, fun s hs => (hVsub hs).2.2.1, _,
    IsScSmooth.of_subset (p1nsi_isScDomain hVo') (fun s hs => (hVsub hs).2.2) hWs,
    fun s hs => ?_⟩
  obtain ⟨hmar', hρ1', -, hsB⟩ := hVsub hs
  refine ⟨hBΛ hsB, hmar', fun η' hη' => ?_⟩
  obtain ⟨hXl, hX1, hX2⟩ := hXr (κf s, σ s) hsB
  have hK := fun y => norm_p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH hH4 (κf s, σ s) y
  have t1 : ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0).1 = κf s := rfl
  have t2 : ∀ y, p1nf4Mu cf ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0).1 y =
      p1nf4Mu cf (κf s) y := fun y => by rw [t1]
  have hY := p1nf4_SB_isRep (N := fun κ y => p1nf4Mu cf κ y) (κ := κf s)
    (Af := p1nf4Aq hA δ h0 hmono hD cf (κf s, σ s))
    (Zf := p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H) (κf s, σ s))
    (X := X (κf s, σ s)) GB hNf hg hρ hρΛ hm hXl hX1 hX2 hρ1'
    (fun y => by rw [← t2 y]; exact hK y) hmar'
  have hR := p1nnMain_isRep hB δ h0 hmono As δs h0s hmonos χ hχ h1B hχ1 hY
  have e : p1nseF0 (fun y => χ y • η' y) = p1nseF0 (fun y => χ y • p1NLocInv y
      (gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s, σ s) y)))) := by
    refine congrArg p1nseF0 (funext fun y => ?_)
    by_cases h : χ y = 0
    · rw [h, zero_smul, zero_smul]
    · obtain ⟨hy, he⟩ := hη' y h
      rw [he, p1ng1KE_act hA δ h0 hmono hD hH (κf s, σ s) hy, retr_coe]
  rw [e]
  exact hR

end Main

section Ghost

variable (As : SectionAtlas (E := E2) sphere3 ncMU)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cg : Pa → p1Conf3}
  (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {H : ℝ} (hH : H < 1)

set_option maxHeartbeats 1600000 in
include hG h1 h1B As hΛ hcg hH in
/-- **The ghost-sphere part of the new section.**  Let `κ_f : S → Pa` and `σ : S → E_{u₀}` be
sc-smooth on an open `U ∋ s₀`, `κ_f` continuous there, `κ_f s₀ ∈ Λ`, and `G` smooth on `ℝ²`.
Then there are an open `V`, `s₀ ∈ V ⊆ U`, and an sc-smooth `W` on `V` into the blocks of
`p1NAtlas` such that for every `s ∈ V`: `κ_f s ∈ Λ`, and `W(s)` represents `0 ⊔ χ η'` for every
`η'` with `η'(y) = G(η_{σ s}(inr (M y)))`, `M = M_{q(κ_f s)}`, on the support of `χ`, where the
height of `M y` is `≤ H`. -/
theorem p1mx_ghost {S : ScBanach} {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U) (hκ₀ : κf s₀ ∈ Λ)
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ W : S 0 → (blocks (p1NAtlas B hB) δ h0 hmono) 0, IsScSmooth V W ∧
        ∀ s ∈ V, κf s ∈ Λ ∧
          ∀ η' : S2 → E2, (∀ y, χ y ≠ 0 → p1nsHt (p1nf4Mu cg (κf s) y) ≤ H ∧
              η' y = Gf (p1NEta hA δ h0 hmono hD (σ s) (Sum.inr (p1nf4Mu cg (κf s) y)))) →
            IsRep (A := p1NAtlas B hB) (t4kkExt false (fun y => χ y • η' y)) (W s) := by
  obtain ⟨X, hX⟩ := p1nn_ghost_inputs hA hG δ h0 hmono As h1 (p1ng1Phi H) (p1ng1Phi_near hH)
  obtain ⟨B', hBo, hB₀, hBΛ, Uf, hUf, hUr⟩ := p1nf4_exists_muFam hΛ hcg (p1nsCst E3 As) δ h0
    hmono hκ₀
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 B) δ h0 hmono
    (p1nsCst_isStdNeck hB) false χ hχ
  -- the moved section
  set F : Pa → ScOperator EU (blocks (p1nsCst E3 As) δ h0 hmono) := fun κ =>
    (Uf κ).comp (X.comp (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp)
  have hFs : IsScSmooth (famDom EU B') (famMap F) := fun n =>
    (Neck.IsScFam.comp hBo (hUf n) (isScFam_const n B' _)).isSck hBo
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp_on hA δ h0 hmono hD hBo hFs hUo hκc hκs hσs
  set V : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B'} with hV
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
  set M := (p1nseMt hB δ h0 hmono contMDiff_p1nnTh p1nnTh_zero).comp T with hM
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
  have hr4 := p1nseMt_isRep hB δ h0 hmono contMDiff_p1nnTh p1nnTh_zero h1B p1nnTh_one hr3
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

section Far

variable {cf cg : Pa → p1Conf3} {gf : S2 → S2} {Gf : E2 → E2}
  (hDB : P1NDense hB δ h0 hmono)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ Λg : Set Pa} (hΛ : IsOpen Λ) (hΛg : IsOpen Λg)
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
  (hcg : ∀ κ ∈ Λg, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)
  {H' H : ℝ} (hH : H < 1) (hH4 : 4 / 5 ≤ H)

local notation "EUB" => p1NEuSc hB δ h0 hmono hDB

include hG h1 h1B δs h0s hmonos hΛ hΛg hcf hcg hH hH4 in
/-- **The new section away from the node as an sc-smooth map into `E_{u₀}`.**  Let `κ_f : S → Pa`,
`σ : S → E_{u₀}` be continuous and sc-smooth on an open `U ∋ s₀`, with `κ_f s₀` in the parameter
sets of both families, margin `≥ 4m` at `s₀`, height bounds `ht(M y), ht(M' y) < H` at `κ_f s₀` on
`{ht ≤ H'} ⊇ supp χ`, the pregluing maps of `η_{σ s}` continuous, and `T(e₁) = e₁`.  Then there are
an open `V`, `s₀ ∈ V ⊆ U`, and `T : S → E_{u₀}` sc-smooth on `V` such that for `s ∈ V` the
parameter sets, the height bounds and the condition `T(y) ≠ -c(y)` persist, and `T(s)` is the
point with section `χ ex_y⁻¹(g(ex η(M y))) ⊔ χ G(η(inr (M' y)))`. -/
theorem p1mx_far {S : ScBanach} (GB : GlueData (p1nsCst E3 As))
    (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gf) (hGf : ContDiff ℝ ∞ Gf) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσc : ContinuousOn σ U) (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    (hκ₀ : κf s₀ ∈ Λ) (hκg : κf s₀ ∈ Λg)
    (hmar : ∀ y : S2, 4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s₀, σ s₀) y)) : S2) : E3))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) (hχH : ∀ y, χ y ≠ 0 → p1nsHt y ≤ H')
    (hbf : ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf (κf s₀) y) < H)
    (hbg : ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cg (κf s₀) y) < H)
    (hUc : ∀ s ∈ U, Continuous (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (σ s))))
    (hz : ∀ s ∈ U, p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) (pt 1) = pt 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ T : S 0 → EUB 0, IsScSmooth V T ∧ ∀ s ∈ V, (κf s ∈ Λ ∧ κf s ∈ Λg) ∧
        (∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf (κf s) y) < H ∧
          p1nsHt (p1nf4Mu cg (κf s) y) < H ∧
          p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) y ∈ p1NLocImg y) ∧
        p1NEta hB δ h0 hmono hDB (T s) =
          p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) := by
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, W₁, hW₁, hr₁⟩ := p1mx_main hA δ h0 hmono hD hG h1 hB h1B As δs h0s hmonos
    hΛ hcf hH hH4 GB hg hm hUo hκc hκs hσc hσs hs₀ hκ₀ hmar χ hχ hχ1
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, W₂, hW₂, hr₂⟩ := p1mx_ghost hA δ h0 hmono hD hG h1 hB h1B As
    hΛg hcg hH hGf hUo hκc hκs hσs hs₀ hκg χ hχ
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  obtain ⟨V₃, hV₃s, hV₃o, hs₃⟩ := mem_nhds_iff.1
    (hκat.eventually ((p1ng1_ht_near hcf hκ₀ hbf).and (p1ng1_ht_near hcg hκg hbg)))
  set V := V₁ ∩ V₂ ∩ V₃ with hV
  have hVo : IsOpen V := (hV₁o.inter hV₂o).inter hV₃o
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  have hVU : V ⊆ U := fun s hs => hV₁U hs.1.1
  have hWs : IsScSmooth V (fun s => W₁ s + W₂ s) :=
    (IsScSmooth.of_subset hVd (fun s hs => hs.1.1) hW₁).add hVd
      (IsScSmooth.of_subset hVd (fun s hs => hs.1.2) hW₂)
  -- the conditions on `V`
  have hcond : ∀ s ∈ V, ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf (κf s) y) < H ∧
      p1nsHt (p1nf4Mu cg (κf s) y) < H ∧
      p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) y ∈ p1NLocImg y := fun s hs y hy => by
    have hb := hV₃s hs.2
    have hb1 : p1nsHt (p1nf4Mu cf (κf s) y) < H := hb.1 y hy
    refine ⟨hb1, hb.2 y hy, ?_⟩
    have hK := (hr₁ s hs.1.1).2.1 y
    rw [p1ng1KE_act hA δ h0 hmono hD hH ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0) hb1.le,
      retr_coe] at hK
    change 1 + inner ℝ (p1lCen (y : E3)) ((p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) y : S2) : E3)
      ≠ 0
    have : 0 < 1 + inner ℝ (p1lCen (y : E3))
        ((p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) y : S2) : E3) :=
      lt_of_lt_of_le (by positivity) hK
    exact this.ne'
  have hrep : ∀ s ∈ V, IsRep (A := p1NAtlas B hB)
      (p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s)) (W₁ s + W₂ s) := fun s hs => by
    have ha := (hr₁ s hs.1.1).2.2 (fun y => p1NLocInv y (p1ng1T hA δ h0 hmono hD cf gf (κf s)
      (σ s) y)) fun y hy => ⟨(hcond s hs y (hχH y hy)).1.le, rfl⟩
    have hb := (hr₂ s hs.1.2).2 (fun y => Gf (p1NEta hA δ h0 hmono hD (σ s)
      (Sum.inr (p1nf4Mu cg (κf s) y)))) fun y hy => ⟨(hcond s hs y (hχH y hy)).2.1.le, rfl⟩
    refine p1ns_isRep_congr ?_ (ha.add hb)
    funext w
    rcases w with y | y
    · exact add_zero _
    · exact zero_add _
  have hcs : ∀ s ∈ V, IsContSection p1NFold
      (p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s)) := fun s hs =>
    p1ng1_sec_cont hA δ h0 hmono hD χ.contMDiff.continuous hχH hGf.continuous hg.continuous
      (hUc s (hVU hs)) fun y hy => (hcond s hs y hy).2.2
  have hχ2 : χ (pt 2) = 0 := hχ.self_of_nhds
  have hmem : ∀ s ∈ V, W₁ s + W₂ s ∈ p1NEu hB δ h0 hmono := fun s hs => by
    refine (mem_p1NEu_iff hB δ h0 hmono).2 ⟨_, hcs s hs, ?_, hrep s hs, ?_⟩
    · have e1 : p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) (Sum.inl (pt 2)) = 0 := by
        change χ (pt 2) • _ = (0 : E2)
        rw [hχ2, zero_smul]
      have e2 : p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) (Sum.inr (pt 2)) = 0 := by
        change χ (pt 2) • _ = (0 : E2)
        rw [hχ2, zero_smul]
      intro a b hab
      have hab' : s(a, b) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hab
      rcases Sym2.eq_iff.1 hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e1.trans e2.symm
      · exact e2.trans e1.symm
    · change χ (pt 1) • p1NLocInv (pt 1) (p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) (pt 1)) = 0
      rw [hz s (hVU hs)]
      have : p1NLocInv (pt 1) (pt 1) = 0 :=
        (congrArg (p1NLocInv (pt 1)) (p1NLocEx_zero (pt 1)).symm).trans (p1NLocInv_ex (pt 1) 0)
      rw [this, smul_zero]
  refine ⟨V, hVo, ⟨⟨hs₁, hs₂⟩, hs₃⟩, hVU,
    scCod (p1n_isScSubspace_Eu hB δ h0 hmono hDB) (fun s => W₁ s + W₂ s),
    isScSmooth_scCod _ hVo hWs hmem, fun s hs => ⟨⟨(hr₁ s hs.1.1).1, (hr₂ s hs.1.2).1⟩,
      hcond s hs, ?_⟩⟩
  refine p1NEta_eq hB δ h0 hmono hDB (hcs s hs) ?_
  have e := scCod_val (p1n_isScSubspace_Eu hB δ h0 hmono hDB) (f := fun s => W₁ s + W₂ s)
    (hmem s hs)
  exact e.symm ▸ hrep s hs

end Far

end Two

end GWMemoir
