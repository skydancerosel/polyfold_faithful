import GWMemoir.P1He2
import GWMemoir.P1NCa5

/-!
# The new section away from the node for a target map depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

The statements of `GWMemoir.P1MXa9` and of the margin in `P1TCa5`, `P1NCa5` with the change of
the target `g_{κ,y}`, `G_{κ,y}` in place of `g`, `G`:

* `p1heT`, `p1heSec`: the moved map and the section cut off at the node;
* **`p1he_far`**: near `s₀` an sc-smooth `T : S → E_{u₀}(B)` with
  `η_{T(s)} = χ ex_y⁻¹(g_{κ,y}(ex η(M y))) ⊔ χ G_{κ,y}(η(inr (M' y)))`;
* **`p1he_margin`**: the margin at the base point, uniformly in the height of the cut-off, for all
  sections which agree with a given map below that height.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-- A map smooth in `(κ, y, w)` at all points over `κ` is continuous in `(y, w)`. -/
lemma p1he_continuous_slice {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {I' : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {H₂ : Type*} [TopologicalSpace H₂] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N] [ChartedSpace H₂ N]
    {G : Pa → S2 → M → N} {κ : Pa}
    (h : ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod I')) I₂ ∞
      (fun q : Pa × S2 × M => G q.1 q.2.1 q.2.2) (κ, y, w)) :
    Continuous fun q : S2 × M => G κ q.1 q.2 :=
  continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := fun q : Pa × S2 × M => G q.1 q.2.1 q.2.2)
      (f := fun q : S2 × M => (κ, q)) (h q.1 q.2).continuousAt
      (continuous_const.prodMk continuous_id).continuousAt

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-! ## 1. The section -/

section Sec

variable (cf cg : Pa → p1Conf3) (gf : Pa → S2 → S2 → S2) (Gf : Pa → S2 → E2 → E2)

/-- **The moved map of the main sphere** `y ↦ g_{κ,y}(ex η_x(M_{p(κ)} y))`. -/
def p1heT (κ : Pa) (x : EU 0) (y : S2) : S2 :=
  gf κ y (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (p1nf4Mu cf κ y)))

/-- **The cut-off new section** `χ ex_y⁻¹(T y) ⊔ χ G_{κ,y}(η_x(inr (M' y)))`. -/
def p1heSec (χ : S2 → ℝ) (κ : Pa) (x : EU 0) : Section E2 twoSpheres :=
  (Sum.elim (fun y => χ y • p1NLocInv y (p1heT hA δ h0 hmono hD cf gf κ x y))
    (fun y => χ y • Gf κ y (p1NEta hA δ h0 hmono hD x (Sum.inr (p1nf4Mu cg κ y)))) : S22 → E2)

variable {cf cg gf Gf}

/-- **The cut-off new section is continuous**, for `χ` supported in `{ht ≤ H'}`, the moved map
`T` continuous and never opposite to `c(y)` on `{ht ≤ H'}`. -/
theorem p1he_sec_cont {χ : S2 → ℝ} (hχc : Continuous χ) {H' : ℝ}
    (hχ : ∀ y, χ y ≠ 0 → p1nsHt y ≤ H') {κ : Pa}
    (hGf : Continuous fun q : S2 × E2 => Gf κ q.1 q.2)
    (hg : Continuous fun q : S2 × S2 => gf κ q.1 q.2)
    {x : EU 0} (hU : Continuous (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)))
    (hT : ∀ y, p1nsHt y ≤ H' → p1heT hA δ h0 hmono hD cf gf κ x y ∈ p1NLocImg y) :
    IsContSection p1NFold (p1heSec hA δ h0 hmono hD cf cg gf Gf χ κ x) := by
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    change ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y
      (χ y • p1NLocInv y (p1heT hA δ h0 hmono hD cf gf κ x y))) y₀
    by_cases hy : p1nsHt y₀ ≤ H'
    · have hTc : Continuous (p1heT hA δ h0 hmono hD cf gf κ x) :=
        hg.comp (continuous_id.prodMk (hU.comp (continuous_inl.comp (p1nf4Mu cf κ).continuous)))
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
    have hc : Continuous fun y : S2 => χ y • Gf κ y (p1NEta hA δ h0 hmono hD x
        (Sum.inr (p1nf4Mu cg κ y))) :=
      hχc.smul (hGf.comp (continuous_id.prodMk (hη.comp (p1nf4Mu cg κ).continuous)))
    refine hc.continuousAt.congr (Eventually.of_forall fun y => ?_)
    exact (tangentCoordChange_self hs2).symm

end Sec

/-! ## 2. The new section as an sc-smooth map -/

section Far

variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (h1B : ∀ j, B.s0 j = 1)
  {cf cg : Pa → p1Conf3} {gf : Pa → S2 → S2 → S2} {Gf : Pa → S2 → E2 → E2}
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
theorem p1he_far {S : ScBanach} (GB : GlueData (p1nsCst E3 As))
    (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))
    (hGf : ∀ κ ∈ Λg, ∀ y v, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × E2 => Gf q.1 q.2.1 q.2.2) (κ, y, v)) {m : ℝ} (hm : 0 < m)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → EU 0}
    (hσc : ContinuousOn σ U) (hσs : IsScSmooth U σ) {s₀ : S 0} (hs₀ : s₀ ∈ U)
    (hκ₀ : κf s₀ ∈ Λ) (hκg : κf s₀ ∈ Λg)
    (hmar : ∀ y : S2, 4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((gf (κf s₀) y (retr (p1ng1Kq hA δ h0 hmono hD cf H (κf s₀, σ s₀) y)) : S2) : E3))
    (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)
    (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1) (hχH : ∀ y, χ y ≠ 0 → p1nsHt y ≤ H')
    (hbf : ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf (κf s₀) y) < H)
    (hbg : ∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cg (κf s₀) y) < H)
    (hUc : ∀ s ∈ U, Continuous (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (σ s))))
    (hz : ∀ s ∈ U, p1heT hA δ h0 hmono hD cf gf (κf s) (σ s) (pt 1) = pt 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∃ T : S 0 → EUB 0, IsScSmooth V T ∧ ∀ s ∈ V, (κf s ∈ Λ ∧ κf s ∈ Λg) ∧
        (∀ y : S2, p1nsHt y ≤ H' → p1nsHt (p1nf4Mu cf (κf s) y) < H ∧
          p1nsHt (p1nf4Mu cg (κf s) y) < H ∧
          p1heT hA δ h0 hmono hD cf gf (κf s) (σ s) y ∈ p1NLocImg y) ∧
        p1NEta hB δ h0 hmono hDB (T s) =
          p1heSec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) := by
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, W₁, hW₁, hr₁⟩ := p1he_main hA δ h0 hmono hD hG h1 hB h1B As δs
    h0s hmonos hΛ hcf hH hH4 GB hg hm hUo hκc hκs hσc hσs hs₀ hκ₀ hmar χ hχ hχ1
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, W₂, hW₂, hr₂⟩ := p1he_ghost hA δ h0 hmono hD hG h1 hB h1B As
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
      p1heT hA δ h0 hmono hD cf gf (κf s) (σ s) y ∈ p1NLocImg y := fun s hs y hy => by
    have hb := hV₃s hs.2
    have hb1 : p1nsHt (p1nf4Mu cf (κf s) y) < H := hb.1 y hy
    refine ⟨hb1, hb.2 y hy, ?_⟩
    have hK := (hr₁ s hs.1.1).2.1 y
    rw [p1ng1KE_act hA δ h0 hmono hD hH ((κf s, σ s) : ((ScBanach.const Pa).prod EU) 0) hb1.le,
      retr_coe] at hK
    change 1 + inner ℝ (p1lCen (y : E3)) ((p1heT hA δ h0 hmono hD cf gf (κf s) (σ s) y : S2) : E3)
      ≠ 0
    have : 0 < 1 + inner ℝ (p1lCen (y : E3))
        ((p1heT hA δ h0 hmono hD cf gf (κf s) (σ s) y : S2) : E3) :=
      lt_of_lt_of_le (by positivity) hK
    exact this.ne'
  have hrep : ∀ s ∈ V, IsRep (A := p1NAtlas B hB)
      (p1heSec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s)) (W₁ s + W₂ s) := fun s hs => by
    have ha := (hr₁ s hs.1.1).2.2 (fun y => p1NLocInv y (p1heT hA δ h0 hmono hD cf gf (κf s)
      (σ s) y)) fun y hy => ⟨(hcond s hs y (hχH y hy)).1.le, rfl⟩
    have hb := (hr₂ s hs.1.2).2 (fun y => Gf (κf s) y (p1NEta hA δ h0 hmono hD (σ s)
      (Sum.inr (p1nf4Mu cg (κf s) y)))) fun y hy => ⟨(hcond s hs y (hχH y hy)).2.1.le, rfl⟩
    refine p1ns_isRep_congr ?_ (ha.add hb)
    funext w
    rcases w with y | y
    · exact add_zero _
    · exact zero_add _
  have hcs : ∀ s ∈ V, IsContSection p1NFold
      (p1heSec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s)) := fun s hs =>
    p1he_sec_cont hA δ h0 hmono hD χ.contMDiff.continuous hχH
      (p1he_continuous_slice (hGf _ (hr₂ s hs.1.2).1))
      (p1he_continuous_slice (hg _ (hr₁ s hs.1.1).1))
      (hUc s (hVU hs)) fun y hy => (hcond s hs y hy).2.2
  have hχ2 : χ (pt 2) = 0 := hχ.self_of_nhds
  have hmem : ∀ s ∈ V, W₁ s + W₂ s ∈ p1NEu hB δ h0 hmono := fun s hs => by
    refine (mem_p1NEu_iff hB δ h0 hmono).2 ⟨_, hcs s hs, ?_, hrep s hs, ?_⟩
    · have e1 : p1heSec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) (Sum.inl (pt 2)) = 0 := by
        change χ (pt 2) • _ = (0 : E2)
        rw [hχ2, zero_smul]
      have e2 : p1heSec hA δ h0 hmono hD cf cg gf Gf χ (κf s) (σ s) (Sum.inr (pt 2)) = 0 := by
        change χ (pt 2) • _ = (0 : E2)
        rw [hχ2, zero_smul]
      intro a b hab
      have hab' : s(a, b) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hab
      rcases Sym2.eq_iff.1 hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e1.trans e2.symm
      · exact e2.trans e1.symm
    · change χ (pt 1) • p1NLocInv (pt 1) (p1heT hA δ h0 hmono hD cf gf (κf s) (σ s) (pt 1)) = 0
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

/-! ## 3. The margin at the base point -/

section Margin

/-- **The margin at the base point, uniformly in the height.** -/
theorem p1he_margin {cf : Pa → p1Conf3} {g : S2 → S2 → S2}
    (hg : Continuous fun q : S2 × S2 => g q.1 q.2) {κ : Pa}
    (hM2 : p1Mob (cf κ) (pt 2) = pt 2) {V : S2 → S2} (hV : Continuous V) (hV2 : V (pt 2) ≠ -pt 2)
    (hrel : ∀ y, g y (V (p1Mob (cf κ) y)) ∈ p1NLocImg y) :
    ∃ m : ℝ, 0 < m ∧ ∃ Hm : ℝ, Hm < 1 ∧ ∀ H : ℝ, Hm ≤ H → H < 1 → ∀ x₀ : EU 0,
      (∀ y, p1nsHt y ≤ (1 + H) / 2 → p1NPre p1NLoc (ηe x₀) (Sum.inl y) = V y) →
      p1NPre p1NLoc (ηe x₀) (Sum.inl (pt 2)) = V (pt 2) → ∀ y : S2,
      4 * m ≤ 1 + inner ℝ (p1lCen (y : E3))
        ((g y (retr (p1ng1Kq hA δ h0 hmono hD cf H
          ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y)) : S2) : E3) := by
  set M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := p1nf4Mu cf κ with hM
  have hMy : ∀ y, M y = p1Mob (cf κ) y := fun _ => rfl
  have hc' : Continuous fun y : S2 => g y (V (p1Mob (cf κ) y)) :=
    hg.comp (continuous_id.prodMk (hV.comp M.continuous))
  have hF : Continuous fun y : S2 => 1 + inner ℝ (p1lCen (y : E3))
      ((g y (V (p1Mob (cf κ) y)) : S2) : E3) :=
    continuous_const.add (p1ng1_continuous_cen.inner (continuous_subtype_val.comp hc'))
  obtain ⟨y₁, -, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := S2)) hF.continuousOn
  set m₁ := 1 + inner ℝ (p1lCen (y₁ : E3)) ((g y₁ (V (p1Mob (cf κ) y₁)) : S2) : E3) with hm₁
  have hm₁0 : 0 < m₁ := p1nc1_img_pos (hrel y₁)
  have hmin' : ∀ y : S2, m₁ ≤ 1 + inner ℝ (p1lCen (y : E3))
      ((g y (V (p1Mob (cf κ) y)) : S2) : E3) := fun y => hmin (mem_univ y)
  -- near the node
  set v₀ : E2 := φp (V (pt 2)) with hv₀
  have hK2 : (φp).symm v₀ = V (pt 2) := p1ng_symm_phi hV2
  have hG : Continuous fun q : S2 × E2 => 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g q.1 ((φp).symm q.2) : S2) : E3) :=
    continuous_const.add (continuous_const.inner (continuous_subtype_val.comp
      (hg.comp (continuous_fst.prodMk ((p1nn_continuous_symm (pt 2)).comp continuous_snd)))))
  have hcen2 : p1lCen ((pt 2 : S2) : E3) = ((pt 2 : S2) : E3) :=
    p1ns_cen_eq (by rw [p1nsHt_pt2]; norm_num)
  have hG0 : m₁ ≤ 1 + inner ℝ ((pt 2 : S2) : E3) ((g (pt 2) ((φp).symm v₀) : S2) : E3) := by
    have h := hmin' (pt 2)
    rwa [hM2, ← hK2, hcen2] at h
  have hev : ∀ᶠ q in 𝓝 ((pt 2 : S2), v₀), m₁ / 2 < 1 + inner ℝ ((pt 2 : S2) : E3)
      ((g q.1 ((φp).symm q.2) : S2) : E3) :=
    hG.continuousAt.eventually (lt_mem_nhds (by linarith))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hrb⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨r, hr, hrr⟩ := Metric.eventually_nhds_iff.1 hpb
  have e1 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖φp w‖ < r / 2 := by
    have h := (continuousAt_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).norm
    have h2 : ‖φp (pt 2 : S2)‖ < r / 2 := by rw [p1ng_phi_pt2, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e2 : ∀ᶠ w in 𝓝 (pt 2 : S2), ‖φp (V w) - v₀‖ < r / 2 := by
    have h : ContinuousAt (fun w => ‖φp (V w) - v₀‖) (pt 2) :=
      ((ContinuousAt.comp (g := fun y : S2 => φp y) (p1nc1_continuousAt_phi hV2)
        hV.continuousAt).sub_const v₀).norm
    have h2 : ‖φp (V (pt 2)) - v₀‖ < r / 2 := by rw [← hv₀, sub_self, norm_zero]; positivity
    exact h.eventually (gt_mem_nhds h2)
  have e3 : ∀ᶠ w in 𝓝 (pt 2 : S2), 1 / 2 < p1nsHt (M.symm w) ∧ pa (M.symm w) := by
    have hs2 : M.symm (pt 2) = pt 2 := by
      have h := M.symm_apply_apply (pt 2)
      rwa [hMy, hM2] at h
    refine ((contMDiff_p1nsHt.continuous.comp M.symm.continuous).continuousAt.eventually
      (lt_mem_nhds (by change 1 / 2 < p1nsHt (M.symm (pt 2)); rw [hs2, p1nsHt_pt2]; norm_num))).and
      ?_
    have hc : Tendsto M.symm (𝓝 (pt 2 : S2)) (𝓝 (pt 2)) := by
      have h := M.symm.continuous.tendsto (pt 2)
      rwa [hs2] at h
    exact hc.eventually hpa
  obtain ⟨H₁, hH₁, hH₁'⟩ := p1ng1_ht_nhds (e1.and (e2.and e3))
  refine ⟨m₁ / 8, by positivity, max H₁ (4 / 5), max_lt hH₁ (by norm_num),
    fun H hH hH1 x₀ hx hx2 y => ?_⟩
  have h8 : 4 * (m₁ / 8) ≤ m₁ := by linarith
  by_cases hy : p1nsHt (p1nf4Mu cf κ y) ≤ H
  · have hK := p1ng1KE_act hA δ h0 hmono hD (cf := cf) hH1
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y) hy
    have h := hmin' y
    rw [hK, retr_coe]
    have e := hx (p1nf4Mu cf κ y) (by linarith)
    change p1NLoc.ex ⟨p1nf4Mu cf κ y, ηe x₀ (Sum.inl (p1nf4Mu cf κ y))⟩ = _ at e
    refine h8.trans ?_
    rw [e]
    exact h
  · have hy' : H < p1nsHt (p1nf4Mu cf κ y) := not_le.1 hy
    obtain ⟨k1, k2, k3, k4⟩ := hH₁' (M y) (lt_of_le_of_lt ((le_max_left _ _).trans hH) hy')
    rw [M.symm_apply_apply] at k3 k4
    have hh45 : 4 / 5 ≤ p1nsHt (p1nf4Mu cf κ y) := ((le_max_right H₁ (4 / 5)).trans hH).trans hy'.le
    have hK := p1ng1Kq_near hA δ h0 hmono hD (cf := cf) (H := H)
      ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) (y := y) hh45
    rw [hK, retr_coe, p1ns_cen_eq k3.le]
    refine le_trans (by linarith) (le_of_lt (hrb k4 (hrr ?_)))
    set w := p1nf4Mu cf κ y with hw
    have hv2 : p1nsZeta p1nsChit (ηe x₀) (Sum.inl (pt 2)) = v₀ := by
      have h := congrArg φp ((p1nc1_ex_chart (y := pt 2) (by rw [p1nsHt_pt2]; norm_num)
        (ηe x₀ (Sum.inl (pt 2)))).symm.trans hx2)
      rw [p1ng_phi_symm, p1ng_phi_pt2, zero_add] at h
      rw [p1nsZeta_neck _ (by rw [p1nsHt_pt2]; norm_num)]
      exact h
    have hZ : p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H)
        ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y =
        p1ng1Phi H w • p1nsZeta p1nsChit (ηe x₀) (Sum.inl w) + (1 - p1ng1Phi H w) • v₀ := by
      rw [← hv2]; rfl
    have hΦ0 : 0 ≤ p1ng1Phi H w := by
      change 0 ≤ 1 - p1nsCut H ((1 + H) / 2) w
      have := Real.smoothTransition.le_one ((p1nsHt w - H) / ((1 + H) / 2 - H))
      change p1nsCut H ((1 + H) / 2) w ≤ 1 at this
      linarith
    have hΦ1 : p1ng1Phi H w ≤ 1 := by
      change 1 - p1nsCut H ((1 + H) / 2) w ≤ 1
      have := Real.smoothTransition.nonneg ((p1nsHt w - H) / ((1 + H) / 2 - H))
      change 0 ≤ p1nsCut H ((1 + H) / 2) w at this
      linarith
    have hsplit : ‖p1ng1Phi H w • (φp w + p1nsZeta p1nsChit (ηe x₀) (Sum.inl w) - v₀)‖ ≤
        p1ng1Phi H w * (r / 2) := by
      by_cases hΦ : p1ng1Phi H w = 0
      · rw [hΦ, zero_smul, zero_mul, norm_zero]
      · have hlt : p1nsHt w ≤ (1 + H) / 2 := by
          by_contra hc
          refine hΦ ?_
          change 1 - p1nsCut H ((1 + H) / 2) w = 0
          rw [p1nsCut_eq_one (by linarith) (le_of_lt (not_le.1 hc)), sub_self]
        have h := congrArg φp ((p1nc1_ex_chart (y := w) (by linarith)
          (ηe x₀ (Sum.inl w))).symm.trans (hx w hlt))
        rw [p1ng_phi_symm] at h
        rw [p1nsZeta_neck _ (by linarith), h, norm_smul, Real.norm_of_nonneg hΦ0]
        exact mul_le_mul_of_nonneg_left (le_of_lt k2) hΦ0
    rw [dist_eq_norm]
    have e4 : φp w + p1nf4Zq hA δ h0 hmono hD cf (p1ng1Phi H)
        ((κ, x₀) : ((ScBanach.const Pa).prod EU) 0) y - v₀ =
        p1ng1Phi H w • (φp w + p1nsZeta p1nsChit (ηe x₀) (Sum.inl w) - v₀) +
          (1 - p1ng1Phi H w) • φp w := by
      rw [hZ]; module
    refine lt_of_le_of_lt (le_of_eq (congrArg norm e4)) ((norm_add_le _ _).trans_lt ?_)
    have e5 : ‖(1 - p1ng1Phi H w) • φp w‖ ≤ (1 - p1ng1Phi H w) * (r / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_of_lt k1) (by linarith)
    have e6 : p1ng1Phi H w * (r / 2) + (1 - p1ng1Phi H w) * (r / 2) = r / 2 := by ring
    linarith

end Margin

end Two

end GWMemoir
