import GWMemoir.P1NN93
import GWMemoir.P1NN34
import GWMemoir.P1NN37

/-!
# Two ghost-bubble charts of one stratum: the new section away from the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and Lemmas 3.14–3.17, for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The main-sphere part (`GWMemoir.P1NN92`) and the ghost-sphere part (`GWMemoir.P1NN93`) of the new
section, cut off away from the node by one function `χ`, form an sc-smooth map into `E_{u₀}`:
the cut-off section is continuous, vanishes near both nodal points, and vanishes at the
stabilization point when the target change maps the moved point to `e₁`.

* `p1ng1_ht_near`: a height bound `ht(M_κ y) < H` on `{ht ≤ H'}` holds for `κ` near `κ₀`;
* `p1ng1T`: the moved map `y ↦ g(ex η(M y))` of the main sphere;
* **`p1ng1_far`**: on a general input space `S` with sc-smooth `κ_f : S → Pa`, `σ : S → E_{u₀}`,
  near `s₀` an sc-smooth `T : S → E_{u₀}` with
  `η_{T(s)} = χ ex_y⁻¹(g(ex η(M y))) ⊔ χ G(η(inr (M' y)))`;
* `p1ng1_far_witness`: joint witness of the hypotheses on `H'`, `H`, `χ` and the two families.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. Uniform height bounds -/

/-- **A height bound on `{ht ≤ H'}` is an open condition on the parameter.** -/
theorem p1ng1_ht_near {Λ : Set Pa} {cf : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) {H' H : ℝ}
    (hb : ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf κ₀ y) < H) :
    ∀ᶠ κ in 𝓝 κ₀, ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf κ y) < H := by
  have hK : IsCompact {y : S2 | p1nsHt y ≤ H'} :=
    (isClosed_le contMDiff_p1nsHt.continuous continuous_const).isCompact
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have hc : ContinuousAt (fun q : Pa × S2 => p1nsHt (p1nf4Mu cf q.1 q.2)) (κ₀, y) :=
    contMDiff_p1nsHt.continuous.continuousAt.comp (contMDiffAt_p1nf4Mu hcf hκ₀ y).continuousAt
  exact hc.eventually (gt_mem_nhds (hb y hy))

/-! ## 2. The new section away from the node -/

section Far

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (cf cg : Pa → p1Conf3) (gf : S2 → S2) (Gf : E2 → E2)

/-- **The moved map of the main sphere** `y ↦ g(ex η_x(M_{p(κ)} y))`. -/
def p1ng1T (κ : Pa) (x : EU 0) (y : S2) : S2 :=
  gf (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (p1nf4Mu cf κ y)))

/-- **The cut-off new section** `χ ex_y⁻¹(T y) ⊔ χ G(η_x(inr (M' y)))`. -/
def p1ng1Sec (χ : S2 → ℝ) (κ : Pa) (x : EU 0) : Section E2 twoSpheres :=
  (Sum.elim (fun y => χ y • p1NLocInv y (p1ng1T hA δ h0 hmono hD cf gf κ x y))
    (fun y => χ y • Gf (p1NEta hA δ h0 hmono hD x (Sum.inr (p1nf4Mu cg κ y)))) : S22 → E2)

variable {cf cg gf Gf}

/-- **The cut-off new section is continuous**, for `χ` supported in `{ht ≤ H'}`, the moved map
`T` continuous and never opposite to `c(y)` on `{ht ≤ H'}`. -/
theorem p1ng1_sec_cont {χ : S2 → ℝ} (hχc : Continuous χ) {H' : ℝ}
    (hχ : ∀ y, χ y ≠ 0 → p1nsHt y ≤ H') (hGf : Continuous Gf) (hg : Continuous gf) {κ : Pa}
    {x : EU 0} (hU : Continuous (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)))
    (hT : ∀ y, p1nsHt y ≤ H' → p1ng1T hA δ h0 hmono hD cf gf κ x y ∈ p1NLocImg y) :
    IsContSection p1NFold (p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ κ x) := by
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    change ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y
      (χ y • p1NLocInv y (p1ng1T hA δ h0 hmono hD cf gf κ x y))) y₀
    by_cases hy : p1nsHt y₀ ≤ H'
    · have hTc : Continuous (p1ng1T hA δ h0 hmono hD cf gf κ x) :=
        hg.comp (hU.comp (continuous_inl.comp (p1nf4Mu cf κ).continuous))
      have h := (hχc.continuousAt (x := y₀)).smul (p1nn_contAt_locInv hTc.continuousAt (hT y₀ hy))
      refine h.congr (Eventually.of_forall fun y => ?_)
      exact (map_smul (tangentCoordChange 𝓘(ℝ, E2) y y₀ y) (χ y) _).symm
    · have hev : ∀ᶠ y in 𝓝 y₀, χ y = 0 := by
        filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
          (lt_mem_nhds (not_le.1 hy))] with y hy'
        by_contra hn
        exact absurd (hχ y hn) (not_le.2 hy')
      refine (continuousAt_const (y := (0 : E2))).congr ?_
      filter_upwards [hev] with y hy'
      rw [hy', zero_smul, map_zero]
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    have hs2 : (pt 2 : S2) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := mem_extChartAt_source _
    have hη : Continuous fun y : S2 => p1NEta hA δ h0 hmono hD x (Sum.inr y) := by
      refine continuous_iff_continuousAt.2 fun y₁ => ?_
      have hc := ((p1NEta_spec hA δ h0 hmono hD x).1 (Sum.inr y₁)).comp
        (continuous_inr : Continuous (Sum.inr : S2 → S22)).continuousAt
      exact hc.congr (Eventually.of_forall fun y => tangentCoordChange_self hs2)
    have hc : Continuous fun y : S2 => χ y • Gf (p1NEta hA δ h0 hmono hD x
        (Sum.inr (p1nf4Mu cg κ y))) :=
      hχc.smul (hGf.comp (hη.comp (p1nf4Mu cg κ).continuous))
    refine hc.continuousAt.congr (Eventually.of_forall fun y => ?_)
    exact (tangentCoordChange_self hs2).symm

variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ Λg : Set Pa} (hΛ : IsOpen Λ) (hΛg : IsOpen Λg)
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
  (hcg : ∀ κ ∈ Λg, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)
  {H' H : ℝ} (hH : H < 1) (hH4 : 4 / 5 ≤ H)

include hG h1 δs h0s hmonos hΛ hΛg hcf hcg hH hH4 in
/-- **The new section away from the node as an sc-smooth map into `E_{u₀}`.**  Let `κ_f : S → Pa`,
`σ : S → E_{u₀}` be continuous and sc-smooth on an open `U ∋ s₀`, with `κ_f s₀` in the parameter
sets of both families, margin `≥ 4m` at `s₀`, height bounds `ht(M y), ht(M' y) < H` at `κ_f s₀` on
`{ht ≤ H'} ⊇ supp χ`, the pregluing maps of `η_{σ s}` continuous, and `T(e₁) = e₁`.  Then there are
an open `V`, `s₀ ∈ V ⊆ U`, and `T : S → E_{u₀}` sc-smooth on `V` such that for `s ∈ V` the
parameter sets, the height bounds and the condition `T(y) ≠ -c(y)` persist, and `T(s)` is the
point with section `χ ex_y⁻¹(g(ex η(M y))) ⊔ χ G(η(inr (M' y)))`. -/
theorem p1ng1_far {S : ScBanach} (GB : GlueData (p1nsCst E3 As))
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
      ∃ T : S 0 → EU 0, IsScSmooth V T ∧ ∀ s ∈ V, (κf s ∈ Λ ∧ κf s ∈ Λg) ∧
        (∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf (κf s) y) < H ∧
          p1nsHt (p1nf4Mu cg (κf s) y) < H ∧
          p1ng1T hA δ h0 hmono hD cf gf (κf s) (σ s) y ∈ p1NLocImg y) ∧
        p1NEta hA δ h0 hmono hD (T s) =
          p1ng1Sec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) := by
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, W₁, hW₁, hr₁⟩ := p1ng1_main hA δ h0 hmono hD hG h1 As δs h0s hmonos
    hΛ hcf hH hH4 GB hg hm hUo hκc hκs hσc hσs hs₀ hκ₀ hmar χ hχ hχ1
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, W₂, hW₂, hr₂⟩ := p1ng1_ghost hA δ h0 hmono hD hG h1 As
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
  have hrep : ∀ s ∈ V, IsRep (A := p1NAtlas A hA)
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
  have hmem : ∀ s ∈ V, W₁ s + W₂ s ∈ p1NEu hA δ h0 hmono := fun s hs => by
    refine (mem_p1NEu_iff hA δ h0 hmono).2 ⟨_, hcs s hs, ?_, hrep s hs, ?_⟩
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
    scCod (p1n_isScSubspace_Eu hA δ h0 hmono hD) (fun s => W₁ s + W₂ s),
    isScSmooth_scCod _ hVo hWs hmem, fun s hs => ⟨⟨(hr₁ s hs.1.1).1, (hr₂ s hs.1.2).1⟩,
      hcond s hs, ?_⟩⟩
  refine p1NEta_eq hA δ h0 hmono hD (hcs s hs) ?_
  have e := scCod_val (p1n_isScSubspace_Eu hA δ h0 hmono hD) (f := fun s => W₁ s + W₂ s)
    (hmem s hs)
  exact e.symm ▸ hrep s hs

end Far

/-! ## 3. Witness -/

/-- **Joint witness** for the two families: for `p = q = p1Std`, `g = id`, the zero section and
the cut-off `p1nnChiW`, with `H' = p1nnH1` and any `H` with `p1nnH1 < H < 1`: the margin holds with
`m = 1/4`, the support of `χ` lies in `{ht ≤ H'}`, the height bounds hold, the pregluing map is
continuous and `T(e₁) = e₁`. -/
theorem p1ng1_far_witness {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) {H : ℝ} (hH : p1nnH1 < H) (κ : Pa) :
    (∀ y : S2, 4 * (1 / 4 : ℝ) ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((id (retr (p1ng1Kq hA δ h0 hmono hD (fun _ : Pa => p1Std) H
        ((κ, 0) : ((ScBanach.const Pa).prod (p1NEuSc hA δ h0 hmono hD)) 0) y)) : S2) : E3)) ∧
      (∀ᶠ y in 𝓝 (pt 2), p1nnChiW y = 0) ∧ (∀ y, p1nsHt y < 19 / 20 → p1nnChiW y = 1) ∧
      (∀ y, p1nnChiW y ≠ 0 → p1nsHt y ≤ p1nnH1) ∧
      (∀ y, p1nsHt y ≤ p1nnH1 → p1nsHt (p1nf4Mu (fun _ : Pa => p1Std) κ y) < H) ∧
      Continuous (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD 0)) ∧
      p1ng1T hA δ h0 hmono hD (fun _ : Pa => p1Std) id κ 0 (pt 1) = pt 1 := by
  obtain ⟨a1, -, -, a4, a5, a6⟩ := p1ng1_main_witness hA δ h0 hmono hD H
    (cf := fun _ : Pa => p1Std) (κ := κ) rfl
  have e : ∀ y, p1nf4Mu (fun _ : Pa => p1Std) κ y = y := fun y => p1Mob_std y
  refine ⟨a1, a4, a5, fun y hy => by have := a6 y hy; rwa [e] at this,
    fun y hy => by rw [e]; exact lt_of_le_of_lt hy hH, ?_, ?_⟩
  · rw [p1NEta_zero, p1NPre_zero]; exact contMDiff_p1NFold.continuous
  · rw [p1ng1T, p1NEta_zero, p1NPre_zero, e]; rfl

end GWMemoir
