import GWMemoir.P1Zf3
import GWMemoir.P1Fin11

/-!
# Every object of the charts has arithmetic genus zero and the class `[ℙ¹]`, II

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4) and
§3.4 (the space `Z_{A,g,m}`), for `Q = S²`, `A = [ℙ¹]`, `g = 0`, `m = 3`.

The space `Z` of a family of charts consists of the stable maps in the images of the charts.  They
all belong to the memoir's space `Z_{A,g,m}`: also the maps which are not holomorphic have
arithmetic genus zero and the class `[ℙ¹]`.

* **`p1zf_genus`**: every object of every chart of every family has arithmetic genus zero;
* **`p1zf_small_class`**: on the families of small size every object of every chart has the class
  `[ℙ¹]`;
* **`p1zf_exists_model`**: below all sizes there is a model with the natural orientation all of
  whose objects have arithmetic genus zero and the class `[ℙ¹]`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The genus -/

section Genus

variable {m : ℕ}

theorem p1zf_genus_one (w : Fin m → S2) (hw : Injective w) : (p1nmSph w hw).arithGenus = 0 :=
  p1soG_genus (k := 0) (ψ := (NodalSurface.Iso.refl (p1nmSph w hw)).φ)
    (NodalSurface.Iso.refl (p1nmSph w hw)).holo (ncard_empty _)

theorem p1zf_genus_two (w : Fin m → S22) (hw : Injective w)
    (hn : ∀ i, ∀ p ∈ twoSpheres.nodes, w i ∉ p) : (twoSpheres.setMarked w hw hn).arithGenus = 0 :=
  p1soG_genus (k := 1) (ψ := (NodalSurface.Iso.refl (twoSpheres.setMarked w hw hn)).φ)
    (NodalSurface.Iso.refl (twoSpheres.setMarked w hw hn)).holo (ncard_singleton _)

theorem p1zf_genus_chain (τ : Equiv.Perm (Fin 3)) : (chain3Dom τ).arithGenus = 0 := by
  refine p1soG_genus (k := 2) (ψ := (NodalSurface.Iso.refl (chain3Dom τ)).φ)
    (NodalSurface.Iso.refl (chain3Dom τ)).holo ?_
  change chain3.X.nodes.ncard = 2
  rw [chain3_nodes]
  refine ncard_pair (α := Sym2 (NTSph 2)) fun h => ?_
  have h1 : NTSph.comp 2 0 (pt 2) ∈ s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := by
    rw [← h]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.1 h1 with h2 | h2
  · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
  · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Every object of every chart has arithmetic genus zero.** -/
theorem p1zf_genus : ∀ i, ∀ α ∈ p1g2Ob D i, α.dom.arithGenus = 0 := by
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) α hα
  · obtain ⟨z, rfl⟩ := hα
    exact p1zf_genus_one pt pt_injective
  · obtain ⟨z, rfl⟩ := hα
    change (p1nfObj s (D.hRN s j) z.down).dom.arithGenus = 0
    by_cases ha0 : z.down.1.1 = 0
    · rw [(p1nfObj_zero_dom_u s (D.hRN s j) z.down ha0).1]
      exact p1zf_genus_two (twoSpheres.marked ∘ p1NLab s)
        (twoSpheres.marked.injective.comp (p1NLab s).injective)
        fun i => twoSpheres.marked_not_nodal (p1NLab s i)
    · rw [(p1nst_obj_ne s (D.hRN s j) z.down ha0).1]
      exact p1zf_genus_one _ _
  · obtain ⟨z, rfl⟩ := hα
    change (p1TripObjF (p1tuLam (D.hΛT j) (p1t1In z.down)) (D.hRT j)
      (p1off2Pt D.CT D.hle isCutoff_stdCutoff z.down)).dom.arithGenus = 0
    by_cases ha0 : (p1off2Pt D.CT D.hle isCutoff_stdCutoff z.down).1.1 = 0
    · rw [p1TripObjF_dom_zero _ (D.hRT j) _ ha0]
      have h := p1tuLam (D.hΛT j) (p1t1In z.down)
      exact p1zf_genus_two (p1TripMarked _ _ ∘ p1TripLab)
        ((p1TripMarked_adm_lam h).inj.comp p1TripLab.injective)
        fun i => (p1TripMarked_adm_lam h).not_nodal (p1TripLab i)
    · rw [p1TripObjF_dom_ne _ (D.hRT j) _ ha0, p1TripDomSaF_eq_sph]
      exact p1zf_genus_one _ _
  · obtain ⟨z, rfl⟩ := hα
    change (p1CObjF (D.hRC s j) isCutoff_stdCutoff (p1cuPt z.down) (p1cdTau s)).dom.arithGenus = 0
    set q := p1cuPt z.down
    by_cases h₁ : q.1.1.1 = 0
    · by_cases h₂ : q.1.1.2 = 0
      · rw [p1CObjF_dom_00 _ _ q _ h₁ h₂]
        exact p1zf_genus_chain _
      · rw [p1CObjF_dom_01 _ _ q _ h₁ h₂]
        exact p1zf_genus_two (p1cdZ01 (nodeSa_c q.1.1.2) ∘ p1cdLab _)
          ((p1cdAdm01 (p1cdPar_c h₂ (p1co_half₂ q))).inj.comp (p1cdLab _).injective)
          fun i => (p1cdAdm01 (p1cdPar_c h₂ (p1co_half₂ q))).not_nodal (p1cdLab _ i)
    · by_cases h₂ : q.1.1.2 = 0
      · rw [p1CObjF_dom_10 _ _ q _ h₁ h₂]
        exact p1zf_genus_two (p1cdZ10 (nodeSa_c q.1.1.1) ∘ p1cdLab _)
          ((p1cdAdm10 (p1cdPar_c h₁ (p1co_half₁ q))).inj.comp (p1cdLab _).injective)
          fun i => (p1cdAdm10 (p1cdPar_c h₁ (p1co_half₁ q))).not_nodal (p1cdLab _ i)
      · rw [(p1cst_obj_ne _ _ _ q h₁ h₂).1]
        exact p1zf_genus_one _ _

end Genus

/-! ## 2. The class -/

/-- The radii `r` for which the objects of the ghost-bubble charts on `A` with radius `r` are near
normal forms. -/
def P1zfRadN {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (r : ℝ) : Prop :=
  ∀ (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.2‖ < r → P1zfNear (p1nfObj s h x)

/-- The transport of `P1zfRadN` along equalities of the data. -/
lemma p1zf_radN_of {r₀ : ℝ} {A₀ : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA₀ : IsStdNeck A₀} {C₀ : NTChart sphTree2 ntCentre2} {hD₀ : P1NDense hA₀ C₀.δ C₀.h0 C₀.hmono}
    (H : P1zfRadN hA₀ C₀.δ C₀.h0 C₀.hmono hD₀ r₀) :
    ∀ (C : NTChart sphTree2 ntCentre2) (A : SectionAtlas (E := E2) twoSpheres
      (fun _ => (pt 2 : S2))) (hA : IsStdNeck A) (hD : P1NDense hA C.δ C.h0 C.hmono),
      C = C₀ → A = A₀ → P1zfRadN hA C.δ C.h0 C.hmono hD r₀ := by
  rintro C A hA hD rfl rfl
  exact H

/-- The radii `r` for which the objects of the charts at `D₁₂₃` on `C` with radius `r` are near
normal forms. -/
def P1zfRadT (C : NTChart sphTree2 ntCentre2) (r : ℝ) : Prop :=
  ∀ {c : p1Conf3} {hG : GlueCharts (ntA2 C)}
    {hσ : P1NSigDisc (ntA2 C)} {hδ0 : 0 < C.δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ}
    (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c rc)
    (x : p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) hG hσ hδ0 hβ rc),
    ‖x.1.2‖ < r → P1zfNear (p1TripObjF h hR x)

/-- The radii `r` for which the objects of the corner charts on `C` with radius `r` are near normal
forms. -/
def P1zfRadC (C : NTChart chain3 ntCentre3) (r : ℝ) : Prop :=
  ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc)
    (τ : Equiv.Perm (Fin 3)), ‖q.1.2‖ < r → P1zfNear (p1CObjF hR hβ q τ)

/-- **On families of small size every object of every chart is near a normal form.** -/
theorem p1zf_small_near : P1faSmall fun F => ∀ i, ∀ α ∈ p1g2Ob F.D i, P1zfNear α := by
  have hDN := p1n_dense (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    (p1nb_glueCharts p1mob8CN) p1mob8CT.hδ p1mob8CT.hδ0
  obtain ⟨r₁, hr₁, H₁⟩ := p1zf_near_N (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono hDN
  obtain ⟨r₂, hr₂, H₂⟩ := p1zf_near_T (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT)
  obtain ⟨r₃, hr₃, H₃⟩ := p1zf_near_C (p1gCC p1mob8CC p1mob8CT)
  refine ⟨{ p1faOne with
    N := fun _ _ => r₁, hN := fun _ _ => hr₁
    T := fun _ _ => r₂, hT := fun _ _ _ _ => hr₂
    C := fun _ _ => r₃, hC := fun _ _ => hr₃ }, fun F hF => ?_⟩
  have hCT := hF.CT
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) α hα
  · obtain ⟨z, rfl⟩ := hα
    exact p1zf_near_sm F.D.hAs F.D.δs F.D.h0s F.D.hmonos _ _ _ _
  · obtain ⟨z, rfl⟩ := hα
    exact p1zf_radN_of (hD₀ := hDN) @H₁ F.D.CT F.D.A F.D.hA F.D.hDN hCT
      (F.NF.hA.trans (by rw [hF.CN])) s (F.D.hRN s j) z.down
      ((p1to_lt z.down).trans_le (hF.rN s j))
  · obtain ⟨z, rfl⟩ := hα
    have H : P1zfRadT F.D.CT r₂ := by rw [hCT]; exact @H₂
    exact H (p1tuLam (F.D.hΛT j) (p1t1In z.down)) (F.D.hRT j)
      (p1off2Pt F.D.CT F.D.hle isCutoff_stdCutoff z.down)
      ((p1to_lt (p1off2Pt F.D.CT F.D.hle isCutoff_stdCutoff z.down)).trans_le (hF.rT j))
  · obtain ⟨z, rfl⟩ := hα
    have H : P1zfRadC F.D.CC r₃ := by
      change P1zfRadC (p1gCC F.D.CC₀ F.D.CT) r₃
      rw [hF.CC₀, hCT]; exact @H₃
    exact H (F.D.hRC s j) isCutoff_stdCutoff (p1cuPt z.down) (p1cdTau s)
      ((p1co_lt (p1cuPt z.down)).trans_le (hF.rC s j))

/-- **On families of small size every object of every chart has arithmetic genus zero and the class
`[ℙ¹]`**, also those which are not holomorphic. -/
theorem p1zf_small_class : P1faSmall fun F => ∀ i, ∀ α ∈ p1g2Ob F.D i,
    α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u :=
  p1zf_small_near.mono fun F h i α hα =>
    (h i α hα).genus_class F.D.CT.hδ0 (F.D.CT.hδ 0).le

/-- **Below all sizes there is a model of `W → Z` with the natural orientation of `∂̄_J` such that
every object of `Z` is a stable map of arithmetic genus zero and of the class `[ℙ¹]`.** -/
theorem p1zf_exists_model (ρ : P1faSize) : ∃ M : P1fbModel, P1faFit ρ M.F ∧ M.Oriented ∧
    ∀ α : (p1g2Cat M.F.D).Obj, α.1.dom.arithGenus = 0 ∧ P1soClass α.1.dom α.1.u := by
  obtain ⟨ρ', h⟩ := p1zf_small_class
  obtain ⟨M, hM, hO⟩ := p1fd_exists_model (ρ.inf ρ')
  refine ⟨M, hM.left, hO, fun α => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 α.2
  exact h M.F hM.right i α.1 hi

end GWMemoir
