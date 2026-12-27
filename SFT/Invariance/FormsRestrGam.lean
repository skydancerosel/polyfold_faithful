import SFT.Perturbation.ProductPositionRestrDeriv
import SFT.Perturbation.ProductPositionRestrFibre
import SFT.Filler.SectionFibreRetract
import SFT.Building.FormAction

/-!
# The restriction of the forms to a part and the projection onto the fibre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 11.2 and 14, §18.3.

* `ChartData.FormData.ev_gam`: the values of `Γ(p) ξ`, the projection of the form `ξ` onto the fibre of the bundle of the chart over `p`.
* `ChartData.FormData.withPr`: the same bundle with another projection onto the image of `T(ℝ × Q) ⊗ ℂ`; the fibres do not change.
* **`PreChart.Part.resF_gam`**: the restriction to a part commutes with these projections: `(Γ(p) ξ) ∘ Te = Γ'(q) (ξ ∘ Te)` if `q` is the part of `p`, for `r = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData.FormData

variable {X : ChartData δ}

/-- **The values of the projection onto the fibre**: `Pr(w_p) · ρ_a ξ` at the points used for the glued surface. -/
theorem ev_gam (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (ξ : X.Fm 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hyk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)) :
    evF 0 y (K.model.gam p ξ) = (K.Pr (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y)).comp (evF 0 y (hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 ξ)) := by
  let hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j := fun c => SmallDiskStructure.agreesOn_j
  have h1 : X.retr p = p := X.retr.apply_eq_self_of_mem_retract hp
  have h2 : tgtRet X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 := tgt_eq hp
  have h3 : K.model.gam p ξ = (bundleRet X.hβ (isBundleBase_tgt X.hβ X.R hk) K.isCxProj.isProjFamily (p.1, ξ)).2 :=
    (K.model.gam_apply (K.model.mem_U hp) ξ).trans (congrArg (fun q : X.Sp 0 => (bundleRet X.hβ (isBundleBase_tgt X.hβ X.R hk) K.isCxProj.isProjFamily (q.1, ξ)).2) h1)
  have h4 := ev_bundleRet X.hβ (isBundleBase_tgt X.hβ X.R hk) K.isCxProj.isProjFamily (tgtDom_of_mem hp) ξ hy (by rw [h2]; exact hyk)
  rw [h2] at h4
  have h5 := mem_dom_of_kept (mem_hatDom hp) hy hyk
  have h6 : wAt X.𝓕.𝔅 X.L X.hB hk p.1 X.β y = wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y :=
    congrArg Prod.snd ((glueMap_proj X.𝓕.𝔅 X.L hk X.hβ p.1 h5).trans (glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 h5).symm)
  rw [h3, ← h6]
  exact h4

theorem gam_mem' (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (ξ : X.Fm 0) : K.model.gam p ξ ∈ K.model.fib ⟨p, hp⟩ := by
  have h1 := K.model.gam_mem (K.model.mem_U hp) ξ
  have h2 : (⟨K.model.base p, K.model.base_mem (K.model.mem_U hp)⟩ : X.O) = ⟨p, hp⟩ := Subtype.ext (K.model.base_eq hp)
  rw [h2, K.model.base_eq hp] at h1
  exact h1

theorem hatRho_gam (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (ξ : X.Fm 0) : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 (K.model.gam p ξ) = K.model.gam p ξ :=
  ((K.mem_fib_iff ⟨p, hp⟩ _).1 (K.gam_mem' hp ξ)).1

/-- **The bundle with another projection** onto the image of `T(ℝ × Q) ⊗ ℂ`. -/
def withPr (K : X.FormData) (Pr : RN X.N → Cx (RN X.N) →L[ℝ] Cx (RN X.N)) (h : IsCxProj J.Jtilde X.L.emb Pr) : X.FormData := { K with Pr := Pr, isCxProj := h }

/-- The fibres do not depend on the projection. -/
theorem fib_withPr (K : X.FormData) {Pr : RN X.N → Cx (RN X.N) →L[ℝ] Cx (RN X.N)} (h : IsCxProj J.Jtilde X.L.emb Pr) (p : X.O) : (K.withPr Pr h).model.fib p = K.model.fib p := by
  ext ξ
  rw [mem_fib_iff, mem_fib_iff]
  have key : ∀ {Pr Pr' : RN X.N → Cx (RN X.N) →L[ℝ] Cx (RN X.N)}, IsCxProj J.Jtilde X.L.emb Pr → IsCxProj J.Jtilde X.L.emb Pr' →
      ξ ∈ gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) Pr p.1.1 → ξ ∈ gluedFib X.hβ X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) Pr' p.1.1 := by
    intro Pr Pr' a b h1
    refine ⟨h1.1, fun y hy hyk v => ?_⟩
    obtain ⟨q, hq⟩ := wAt_mem p.2 y hy hyk
    obtain ⟨w, hw⟩ := a.into q (evF 0 y ξ v)
    have h2 := h1.2 y hy hyk v
    rw [← hq] at h2 ⊢
    rw [← h2, hw, b.self]
  exact ⟨key h K.isCxProj, key K.isCxProj h⟩

end ChartData.FormData

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : GWMemoir.Neck.IsCutoff β} {S : D.Dom hβ} {S' : 𝔮.D'.Dom hβ}

set_option maxHeartbeats 800000 in
include 𝔮 in
/-- **The maps before the projection to `ℝ × Q` agree at the points of the part.** -/
theorem wAt_part (K' : (𝔮.D'.chart S').FormData) {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (hr : ∀ m, p.1.1 m = 0)
    (hqe : q = (𝔮.D'.chart S').retr (𝔮.res p)) (h : 𝔮.IsPieceAt S S' p q) {y : (NodedSurface.sigma Y').S} (hy : y ∉ (endSystem δ hC).pts) (hy' : e y ∉ (endSystem δ hB).pts)
    (hyd : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1)) (hk : y ∈ (𝔮.D'.𝓕.𝔅.necks hC).kept (hatPar q.1)) (hk' : e y ∈ (D.𝓕.𝔅.necks hB).kept (hatPar p.1)) :
    wAt 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC (𝔮.D'.𝓕.agrees_parO q) q.1 β y = wAt D.𝓕.𝔅 L hB (D.𝓕.agrees_parO p) p.1 β (e y) := by
  obtain ⟨hp, hq, l, hW, Φ, hΦ⟩ := h
  have hx : p.1 ∈ glueDom hB := ChartData.mem_glueDom hp
  have hqg : gluePar q.1 = gluePar (𝔮.res p).1 := gluePar_floor 𝔮.top (by rw [hqe]; rfl)
  have hloc : pval hW.clopen.1 (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) = ChartData.pr (X := D.chart S) p (e y) := by
    have hz' : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := hqg ▸ hyd
    have h1 : e y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1) := ((𝔮.glueEmb hx hr).mem_dom_iff y).2 hz'
    have h2 : ChartData.pr (X := D.chart S) p (e y) ∈ ChartData.pr (X := D.chart S) p '' (range e ∩ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1)) := ⟨e y, ⟨⟨y, rfl⟩, h1⟩, rfl⟩
    have h3 := hΦ ⟨_, h2⟩ y hz' rfl
    exact congrArg (pval hW.clopen.1) ((congrArg Φ.φ.symm.φ h3.symm).trans (Φ.φ.symm_φ_apply _))
  have hnp : ChartData.pr (X := 𝔮.D'.chart S') q y ∉ ((ChartData.glued q hq).ends δ).pts := fun h1 => hy
    (((neckGluing_building 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC (𝔮.D'.𝓕.agrees_parO q) (ChartData.mem_hatDom hq) (K'.good q hq).free (ChartData.isBuilding hq)).pts y ((below_eq_dom 𝔮.D'.𝓕.𝔅 hC (ChartData.mem_hatDom hq)).symm.subset hyd)).1 h1)
  have hu : (ChartData.glued q hq).data.u (ChartData.pr (X := 𝔮.D'.chart S') q y) = (ChartData.glued p hp).data.u (ChartData.pr (X := D.chart S) p (e y)) := by
    have h1 : Φ.φ.φ (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) = ChartData.pr (X := 𝔮.D'.chart S') q y := Φ.φ.symm.symm_φ_apply _
    have h2 := Φ.isoAlong (d := δ) |>.map (Φ.φ.symm.φ (ChartData.pr (X := 𝔮.D'.chart S') q y)) fun h3 => hnp (h1 ▸ (Φ.isoAlong (d := δ) |>.pts _).2 h3)
    rw [h1] at h2
    exact h2.trans (congrArg (ChartData.glued p hp).data.u hloc)
  have h1 := emb_glueQ (𝔮.D'.𝓕.agrees_parO q) (ChartData.wAt_mem (X := 𝔮.D'.chart S') hq y hy hk)
  have h2 := emb_glueQ (D.𝓕.agrees_parO p) (ChartData.wAt_mem (X := D.chart S) hp (e y) hy' hk')
  exact h1.symm.trans ((congrArg L.emb hu).trans h2)

set_option maxHeartbeats 800000 in
/-- **The restriction to a part commutes with the projections onto the fibres.** The projections in `(ℝ × ℝᴺ) ⊗ ℂ` are the same for the building and for the part. -/
theorem resF_gam (K : (D.chart S).FormData) (K' : (𝔮.D'.chart S').FormData) {p : (D.chart S).Sp 0} {q : (𝔮.D'.chart S').Sp 0} (hr : ∀ m, p.1.1 m = 0) (hg : 𝔮.Good S p)
    (hqe : q = (𝔮.D'.chart S').retr (𝔮.res p)) (h : 𝔮.IsPieceAt S S' p q) (ξ : (D.chart S).Fm 0) :
    (𝔮.hR.resF hC hB N 0 (K.model.gam p ξ) : (𝔮.D'.chart S').Fm 0) = (K'.withPr K.Pr K.isCxProj).model.gam q (𝔮.hR.resF hC hB N 0 ξ) := by
  have hp : p ∈ (D.chart S).O := h.choose
  have hq : q ∈ (𝔮.D'.chart S').O := h.choose_spec.choose
  have hx : p.1 ∈ glueDom hB := ChartData.mem_glueDom hp
  have hq1 : q.1.2.1 = (𝔮.res p).1.2.1 := by rw [hqe]; rfl
  have ha := hatPar_mem (ChartData.mem_hatDom hp)
  have ha' := hatPar_mem (ChartData.mem_hatDom hq)
  have haa := fun i => 𝔮.hatPar_res (x := p.1) (x' := q.1) hq1 i
  have hcl := fun i h0 y hy => 𝔮.closed_of_ne hx hr i h0 y hy
  set K'' := K'.withPr K.Pr K.isCxProj with hK''
  have hfix : hatRho 𝔮.D'.𝓕.𝔅 hC hβ (hatPar q.1) 0 (𝔮.hR.resF hC hB N 0 (K.model.gam p ξ)) = 𝔮.hR.resF hC hB N 0 (K.model.gam p ξ) :=
    (𝔮.hR.hatRho_resF 𝔮.restr.disc 𝔮.agree.nodes ha ha' haa hcl hβ _).trans (congrArg _ (K.hatRho_gam hp ξ))
  refine hfix.symm.trans (Eq.trans ?_ (K''.hatRho_gam hq (𝔮.hR.resF hC hB N 0 ξ)))
  refine hatOp_congr mulI_mulI _ _ hβ ha' fun y hy hm => ?_
  have hym := 𝔮.hR.mem_mid_of_restr (hB := hB) 𝔮.restr.disc 𝔮.agree.nodes ha ha' haa hcl hm hy
  have hyd : y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar q.1) := ChartData.mid_subset_dom (X := 𝔮.D'.chart S') hq hm
  have hy' : e y ∉ (endSystem δ hB).pts := fun h1 => hy ((𝔮.hR.embCompat hC hB).pts y h1)
  have hk := mid_subset_kept 𝔮.D'.𝓕.𝔅 hC (ChartData.mem_hatDom hq) hm
  have hk' := mid_subset_kept D.𝓕.𝔅 hB (ChartData.mem_hatDom hp) hym
  have hw := 𝔮.wAt_part K' hr hqe h hy hy' hyd hk hk'
  have e1 := K.ev_gam hp ξ hy' hk'
  have e2 := K''.ev_gam hq (𝔮.hR.resF hC hB N 0 ξ) hy hk
  have e3 : hatRho 𝔮.D'.𝓕.𝔅 hC hβ (hatPar q.1) 0 (𝔮.hR.resF hC hB N 0 ξ) = 𝔮.hR.resF hC hB N 0 (hatRho D.𝓕.𝔅 hB hβ (hatPar p.1) 0 ξ) := 𝔮.hR.hatRho_resF 𝔮.restr.disc 𝔮.agree.nodes ha ha' haa hcl hβ ξ
  refine (𝔮.hR.ev_resF hC hB 0 _ y).trans (Eq.trans ?_ e2.symm)
  refine (congrArg (fun T => T.comp (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y)) e1).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun w T => (K.Pr w).comp T) hw.symm ((𝔮.hR.ev_resF hC hB 0 _ y).symm.trans (congrArg (evF 0 y) e3.symm)))
  rfl

end PreChart.Part

end SFT
