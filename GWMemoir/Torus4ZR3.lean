import GWMemoir.Torus4ZR2

/-!
# `T4zkFormsC` from the hat gluing of forms on the splitting `12 | 34`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), §3.3
(Lemma 3.17, pp. 72–74) with Theorem 2.55 (p. 56) for the fibres, §4.3 (the hat gluing of forms
and (4.18), p. 116), and §3.6 (Proposition 3.39, p. 98).

The fibre part of the chart map of the splitting `s` at `a ≠ 0` is the fibre part `Ĝ(a)` of the
chart map of `12 | 34`, followed by the relabelling `M_{s, λ(a)}⁻¹` of the smooth chart
(`GWMemoir.Torus4ZR2`):

  `Φ̂_s(a) = P_s(a) ∘ Ĝ(a)`,   `Γ̂_s(a) = Ĝ'(a) ∘ P'_s(a)`.

Here `Ĝ(a) : F(c₀) → F₀` is the hat gluing `⊕̂_a` of the forms on the glued surface, read on `S²`
through `Ψ_a⁻¹` (the form counterpart of `T4nFwdFam`), and `Ĝ'(a)` its inverse on
`{ρ_a ξ = ξ}` (the counterpart of `T4nInvFam`).

* `T4zrHatC`: the statement on `Ĝ`, `Ĝ'` alone (no relabelling, the chart objects of
  `12 | 34`): the two inverse identities, `Ĝ(a) To_j fGlue_j(a, η) = D ξ_p` with
  `ξ_p = φ_q(q) + ⊕_a η ∘ Ψ_a⁻¹` (`t4mXi`), and the class `IsScFam n` for every `n` near every
  `a ≠ 0`;
* `zr_tau_rel`: the point of the smooth chart isomorphic to `Ψ_{s, j}(p)` is
  `(m_s(λ(a)), [ξ_p ∘ M_{s, λ(a)}⁻¹])`;
* **`t4zr_formsC`**: `T4zrHatC` gives `T4zkFormsC` for all three splittings;
* `t4zr_hatC_witness`: `T4zrHatC` holds on the family without nodal charts;
* **`memoir_theorem_1_12_torus4_zr`**: `memoir_theorem_1_12_torus4_zk` with `HF` replaced by
  `T4zrHatC`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The statement on the hat gluing of forms -/

section Hat

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

variable (Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (Ĝ' : ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀))

/-- **The hat gluing of forms on `12 | 34`, read on `S²`**: families `Ĝ(a) : F(c₀) → F₀` and
`Ĝ'(a) : F₀ → F(c₀)` with, at the parameters `a ≠ 0` of the points `p` of the nodal charts,
* `ρ_a Ĝ' Ĝ ξ = ξ` for `ρ_a ξ = ξ`, and `Ĝ ρ_a Ĝ' w = w`;
* `Ĝ(a) To_j fGlue_j(a, η_p) = D ξ_p`, `ξ_p = φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹` (`t4mXi`): the hat
  gluing of the filled section is `∂̄` of the glued map, equation (4.18);
* near every such `a`, an open set of parameters `a' ≠ 0` of points of the chart on which `Ĝ` and
  `Ĝ'` are in the class `IsScFam n` for every `n`.

It is the form counterpart of `T4nFwdFam` and `T4nInvFam` (memoir Theorem 2.55 near the nodes). -/
def T4zrHatC : Prop :=
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 → ∀ ξ,
    t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ → t4zhRho L hsq c₀ 0 p.1.1 (Ĝ' p.1.1 0 (Ĝ p.1.1 0 ξ)) = ξ) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 → ∀ w,
    Ĝ p.1.1 0 (t4zhRho L hsq c₀ 0 p.1.1 (Ĝ' p.1.1 0 w)) = w) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 →
    Ĝ p.1.1 0 (t4zhTo L hsq c₀ (qs j) 0 (fGlue (torus4NodeJ J₀ hsq)
      (t4zFam L c₀ qs j).hsm (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (t4zFam L c₀ qs j).hG p.1)) =
      crSc (torusJ L J₀ hsq) Gs δs h0s hmonos 0
        (t4mXi L hsq As δs h0s hmonos (t4zFam L c₀ qs) j p)) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 →
    ∃ B : Set ℂ, IsOpen B ∧ p.1.1 ∈ B ∧
      (∀ a ∈ B, ∃ y : t4gOQ L hsq (t4zFam L c₀ qs j), y.1.1 = a ∧ a ≠ 0) ∧
      ∀ n, IsScFam n ℂ _ _ B Ĝ ∧ IsScFam n ℂ _ _ B Ĝ')

end Hat

/-! ## 2. The point of the smooth chart over a point of the chart `(s, j)` -/

section Tau

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
  {q' : TorusQ L} {As : SectionAtlas (E := E) sphere3 (fun _ => q')}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L}

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- `a ∈ t4kΛ` at the points of the nodal charts over `a ≠ 0`. -/
lemma zr_mem_t4kΛ {j : Fin N} (p : t4gOQ L hsq (c j)) (ha : p.1.1 ≠ 0) : p.1.1 ∈ t4kΛ :=
  ⟨ha, saQCore_half p⟩

/-- **The point of the smooth chart isomorphic to `Ψ_{s, j}(p)`** is
`(m_s(λ(a)), [ξ_p ∘ M_{s, λ(a)}⁻¹])`. -/
theorem zr_tau_rel {s : Fin 3} {j : Fin N} {p : (PN s j).O} {z : (PS).O}
    (f : StableMap.Iso ((PN s j).obj p).1 ((PS).obj z).1) :
    ∃ ha : p.down.1.1 ≠ 0, z = ((t4gMsΛ s ⟨t4gLam p.down.1.1, t4gLam_mem ha (saQCore_half p.down)⟩,
      ULift.up (QuotientAddGroup.mk (t4rI As δs h0s hmonos (zrMob s p.down.1.1).symm 0
        (t4mXi L hsq As δs h0s hmonos c j p.down)))) :
          Torus4O torus4ΛStd L As δs h0s hmonos) := by
  have ha : p.down.1.1 ≠ 0 := t4g_ne_zero_of_iso_sm f
  refine ⟨ha, ?_⟩
  set κ : torus4ΛStd := ⟨t4gLam p.down.1.1, t4gLam_mem ha (saQCore_half p.down)⟩
  set ξ := t4mXi L hsq As δs h0s hmonos c j p.down
  set x' := t4rI As δs h0s hmonos (zrMob s p.down.1.1).symm 0 ξ
  have hM : zrMob s p.down.1.1 = t4gMob s κ := zrMob_of (zr_mem_t4kΛ p.down ha)
  have hx' : ∀ y : S2, torusPi L (torusEta x' (t4gMob s κ y)) = torusPi L (torusEta ξ y) := by
    intro y
    rw [t4rI_eta]
    change torusPi L (torusEta ξ ((zrMob s p.down.1.1).symm (t4gMob s κ y))) = _
    rw [hM, Diffeomorph.symm_apply_apply]
  have e := t4g_node_eq_smooth_rel s p ha ξ (t4m_lift L hsq As δs h0s hmonos c j p.down ha)
  obtain ⟨g⟩ := t4g_sm_rel_iso L hsq hskew s κ ξ x' (nodeWeights 0) hx'
  rw [← e] at g
  exact t4g_eq_of_iso (Φ := PS) (f.symm.trans g)

end Tau

/-! ## 3. `T4zkFormsC` from `T4zrHatC` -/

section Forms

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
    (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) hL)
      t4g_csClosed t4g_pointFinite))

variable {L hsq hskew As Gs δs h0s hmonos c₀ qs}

local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "hdF" => sphere3_formsDense (torusJ L J₀ hsq) q' As δs h0s hmonos

variable {Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos)}
  {Ĝ' : ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀)}

/-- **`T4zkFormsC` from the hat gluing of forms on `12 | 34`**: with the relabelling families
`P_s`, `P'_s` of `zr_exists_rel`, `Φ̂_s(a) = P_s(a) ∘ Ĝ(a)` and `Γ̂_s(a) = Ĝ'(a) ∘ P'_s(a)`
satisfy `T4zkFormsC` for all three splittings. -/
theorem t4zr_formsC (HG : T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ Ĝ') :
    ∃ Φh Γh, T4zkFormsC L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 Φh Γh := by
  choose P P' hP hP' hPf using fun s => zr_exists_rel (torusJ L J₀ hsq) As δs h0s hmonos s
  obtain ⟨H1, H2, H3, H4⟩ := HG
  refine ⟨fun s a => (P s a).comp (Ĝ a), fun s a => (Ĝ' a).comp (P' s a), ?_, ?_, ?_, ?_⟩
  · intro s j x hx ξ hξ
    have hΛ := zr_mem_t4kΛ x.down hx
    change t4zhRho L hsq c₀ 0 x.down.1.1 (Ĝ' x.down.1.1 0 (P' s x.down.1.1 0
      (P s x.down.1.1 0 (Ĝ x.down.1.1 0 ξ)))) = ξ
    rw [zr_pullRep_inv (hP' s _ hΛ) (hP s _ hΛ)]
    exact H1 j x.down hx ξ hξ
  · intro s j x hx w
    have hΛ := zr_mem_t4kΛ x.down hx
    change P s x.down.1.1 0 (Ĝ x.down.1.1 0 (t4zhRho L hsq c₀ 0 x.down.1.1
      (Ĝ' x.down.1.1 0 (P' s x.down.1.1 0 w)))) = w
    rw [H2 j x.down hx]
    exact zr_pullRep_inv' (hP s _ hΛ) (hP' s _ hΛ) w
  · intro s j x z hxz
    obtain ⟨f⟩ := (t4zt_rel_iff x z).1 hxz
    obtain ⟨hx, hz⟩ := zr_tau_rel f
    have hΛ := zr_mem_t4kΛ x.down hx
    change P s x.down.1.1 0 (Ĝ x.down.1.1 0 _) = _
    rw [H3 j x.down hx, zr_crSc_pull Gs (zrMob_symm_holo s x.down.1.1) (hP s _ hΛ), hz]
    rfl
  · intro s j x z hxz
    obtain ⟨f⟩ := (t4zt_rel_iff x z).1 hxz
    have hx : x.down.1.1 ≠ 0 := t4g_ne_zero_of_iso_sm f
    have hΛ := zr_mem_t4kΛ x.down hx
    obtain ⟨B₁, hB₁o, haB₁, hB₁, hfam₁⟩ := H4 j x.down hx
    obtain ⟨B₂, hB₂o, haB₂, -, hfam₂⟩ := hPf s _ hΛ
    have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
    refine ⟨B₁ ∩ B₂, hBo, ⟨haB₁, haB₂⟩, fun a ha => ?_, fun n => ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy, ha0⟩ := hB₁ a ha.1
      exact ⟨ULift.up y, hy, ha0⟩
    · exact IsScFam.comp hBo ((hfam₂ n).1.mono inter_subset_right)
        ((hfam₁ n).1.mono inter_subset_left)
    · exact IsScFam.comp hBo ((hfam₁ n).2.mono inter_subset_left)
        ((hfam₂ n).2.mono inter_subset_right)

/-- **`T4zFibCharts` for the common-atlas family from the hat gluing of forms on `12 | 34`.** -/
theorem t4zr_fibCharts
    (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) s j)
    (HG : T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ Ĝ') :
    T4zFibCharts L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) := by
  obtain ⟨Φh, Γh, H⟩ := t4zr_formsC (hskew := hskew) hL h322 HG
  exact t4zk_fibCharts_fam HN H

end Forms

/-! ## 4. Witness -/

section Witness

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (qs : Fin 0 → TorusQ L)

/-- **`T4zrHatC` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zr_hatC_witness :
    ∃ Ĝ Ĝ', T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ Ĝ' :=
  ⟨fun _ => t4zkZero _ _, fun _ => t4zkZero _ _, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0⟩

end Witness

/-! ## 5. Theorem 1.12 on `Z_{0,4}(T^{2n})` with the fibre charts from the hat gluing of forms -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "HS" => t4zh_same L hsq hskew As δs h0s hmonos c₀ qs (hLK) (hKK)

variable (Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (Ĝ' : ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀))
  (HG : T4zrHatC L hsq As Gs δs h0s hmonos c₀ qs Ĝ Ĝ')
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j)) HG

set_option quotPrecheck false in
local notation "HT" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) (HS))

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HT)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HT)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HT) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT) k' δ' hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), as
`memoir_theorem_1_12_torus4_zk` with the families `T4zkFormsC` of all three splittings built from
the hat gluing of forms on `12 | 34` (`T4zrHatC`, satisfiable by `t4zr_hatC_witness`) and the
relabellings of the smooth chart on the forms (`zr_exists_rel`, `t4zr_formsC`).

The other hypotheses are those of `memoir_theorem_1_12_torus4_zk`: Gromov compactness, an
orientation `o` of the canonical representative, an sc-smooth `ev = (ev₁, γ)`, and the sheet
formula at `τ = vol_Λ ⊗ b` (`T4fSheet`).  Then bump functions and `∂Z = ∅` hold, and there is a
control pair `(n, U')` such that every admissible perturbation inherited from `o` gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zr [Fact L.Cocompact]
    (hcs : GromovCompactness (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ))
    (o : OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FbZ) (PZ) (cZ)) rfl _
      (dbarFunctor_mem_fredholm (hZ)).1)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ)
      (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ) (PZ) (ιZ)
      (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zh L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) k' δ' hδs hcs o ho
    ev hev hm₀ hsheet

end Final

end GWMemoir
