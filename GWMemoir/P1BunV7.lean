import GWMemoir.P1BunV6

/-!
# The glued points of the nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15), §3
(Theorem 3.5) and Lemma 3.17 (pp. 72–74).

For a point of a nodal chart with all gluing parameters `≠ 0` the domain of the stable map is
identified with `sphere3` by exactly one isomorphism; in these coordinates the stable map is
`M_c ∘ G ∘ Θ` and the forms represented by the fibre are read on `S²`.

* `p1bvg_iso_N`, `p1bvg_iso_T`, `p1bvg_iso_C`: the identification;
* **`p1bvg_pt_N`**, **`p1bvg_pt_T`**, **`p1bvg_pt_C`**: the data `P1bvgPt` at the glued points of
  the charts `N_{s,j}`, `T_j`, `C_{s,j}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Realisations read on `sphere3` along equal stable maps -/

section Cast

variable {L : Type 1} {g₀ : L} {J : L → L} {d : ℝ}

/-- The map does not change along equal stable maps. -/
lemma p1bvg_cast_u {α α₀ : StableMap omS2 3 3 d} (h : α = α₀) (φ : α.dom.Iso sphere3) :
    ∃ φ₀ : α₀.dom.Iso sphere3, ∀ y, α.u (φ.symm.φ y) = α₀.u (φ₀.symm.φ y) := by
  subst h; exact ⟨φ, fun _ => rfl⟩

lemma p1bvg_cast_out {α α₀ : StableMap omS2 3 3 d} (h : α = α₀)
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α₀.dom α₀.u)
    (P : P1Bz10At L g₀ J α₀.dom α₀.u) {v : L} {ζ : Form E2 α.dom} (hv : (e.mpr P).Rep v ζ)
    (φ : α.dom.Iso sphere3) : ∃ (φ₀ : α₀.dom.Iso sphere3) (ζ₀ : Form E2 α₀.dom), P.Rep v ζ₀ ∧
      φ.symm.pullbackForm ζ = φ₀.symm.pullbackForm ζ₀ := by
  subst h; exact ⟨φ, ζ, hv, rfl⟩

lemma p1bvg_cast_into {α α₀ : StableMap omS2 3 3 d} (h : α = α₀)
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α₀.dom α₀.u)
    (P : P1Bz10At L g₀ J α₀.dom α₀.u) {v : L} {ζ : Form E2 α.dom} (φ : α.dom.Iso sphere3)
    (hv : ∀ (φ₀ : α₀.dom.Iso sphere3) (ζ₀ : Form E2 α₀.dom),
      φ.symm.pullbackForm ζ = φ₀.symm.pullbackForm ζ₀ →
      (∀ y, α.u (φ.symm.φ y) = α₀.u (φ₀.symm.φ y)) → P.Rep v ζ₀) :
    (e.mpr P).Rep v ζ := by
  subst h; exact hv φ ζ rfl fun _ => rfl

variable {lab : Fin 3 ↪ Fin 5}

lemma p1bvg_forget_u {α α₀ : StableMap omS2 5 3 d} (h : α = α₀)
    (φ : (α.dom.forgetMarked lab).Iso sphere3) :
    ∃ φ₀ : (α₀.dom.forgetMarked lab).Iso sphere3,
      ∀ y, α.u (φ.symm.φ y) = α₀.u (φ₀.symm.φ y) := by
  subst h; exact ⟨φ, fun _ => rfl⟩

/-- Forms on an object equal to `α₀`. -/
lemma p1bvg_forget_out {α α₀ : StableMap omS2 5 3 d} (hα : α = α₀) {U' : α₀.dom.S → S2}
    (hU : α₀.u = U') (P : P1Bz10At L g₀ J α₀.dom U') {v : L} {ζ : Form E2 α.dom}
    (hv : (p1bz13Eq hα (p1bz13Map hU P)).Rep v ζ) (φ : (α.dom.forgetMarked lab).Iso sphere3) :
    ∃ (φ₀ : (α₀.dom.forgetMarked lab).Iso sphere3) (ζ₀ : Form E2 α₀.dom), P.Rep v ζ₀ ∧
      φ.symm.pullbackForm (show Form E2 (α.dom.forgetMarked lab) from ζ) =
        φ₀.symm.pullbackForm (show Form E2 (α₀.dom.forgetMarked lab) from ζ₀) := by
  subst hα; subst hU; exact ⟨φ, ζ, hv, rfl⟩

lemma p1bvg_forget_into {α α₀ : StableMap omS2 5 3 d} (hα : α = α₀) {U' : α₀.dom.S → S2}
    (hU : α₀.u = U') (P : P1Bz10At L g₀ J α₀.dom U') {v : L} {ζ : Form E2 α.dom}
    (φ : (α.dom.forgetMarked lab).Iso sphere3)
    (hv : ∀ (φ₀ : (α₀.dom.forgetMarked lab).Iso sphere3) (ζ₀ : Form E2 α₀.dom),
      φ.symm.pullbackForm (show Form E2 (α.dom.forgetMarked lab) from ζ) =
        φ₀.symm.pullbackForm (show Form E2 (α₀.dom.forgetMarked lab) from ζ₀) →
      (∀ y, α.u (φ.symm.φ y) = α₀.u (φ₀.symm.φ y)) → P.Rep v ζ₀) :
    (p1bz13Eq hα (p1bz13Map hU P)).Rep v ζ := by
  subst hα; subst hU; exact hv φ ζ rfl fun _ => rfl

section ObjSa

variable {a l κ : ℂ} (h : P1TripLam l κ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {U : S2 → S2}
  (hr : P1NRegSa a ha0 ha U) (har : P1NAreaSa a ha0 ha U)

/-- Forms on an object equal to `p1toObjSa`, read on `S²`. -/
lemma p1bvg_obj_out {α : StableMap omS2 5 3 d} (hα : α = p1toObjSa h ha0 ha d U hr har)
    {U' : S2 → S2} (hU : U = U') (P : P1Bz10At L g₀ J sphere3 U') {v : L} {ζ : Form E2 α.dom}
    (hv : (p1bz13Eq hα (p1bvObjP h ha0 ha d hr har (p1bz13Map (X := sphere3) hU P))).Rep v ζ)
    (φ : (α.dom.forgetMarked p1TripLab).Iso sphere3) :
    ∃ (φ₀ : ((p1toObjSa h ha0 ha d U hr har).dom.forgetMarked p1TripLab).Iso sphere3)
      (ζ₀ : Form E2 sphere3), P.Rep v ζ₀ ∧
      φ.symm.pullbackForm (show Form E2 (α.dom.forgetMarked p1TripLab) from ζ) =
        φ₀.symm.pullbackForm (show Form E2
          ((p1toObjSa h ha0 ha d U hr har).dom.forgetMarked p1TripLab) from ζ₀) := by
  subst hα; subst hU; exact ⟨φ, ζ, hv, rfl⟩

lemma p1bvg_obj_into {α : StableMap omS2 5 3 d} (hα : α = p1toObjSa h ha0 ha d U hr har)
    {U' : S2 → S2} (hU : U = U') (P : P1Bz10At L g₀ J sphere3 U') {v : L} {ζ : Form E2 α.dom}
    (φ : (α.dom.forgetMarked p1TripLab).Iso sphere3)
    (hv : ∀ (φ₀ : ((p1toObjSa h ha0 ha d U hr har).dom.forgetMarked p1TripLab).Iso sphere3)
      (ζ₀ : Form E2 sphere3),
      φ.symm.pullbackForm (show Form E2 (α.dom.forgetMarked p1TripLab) from ζ) =
        φ₀.symm.pullbackForm (show Form E2
          ((p1toObjSa h ha0 ha d U hr har).dom.forgetMarked p1TripLab) from ζ₀) →
      (∀ y, α.u (φ.symm.φ y) = U' (φ₀.symm.φ y)) → P.Rep v ζ₀) :
    (p1bz13Eq hα (p1bvObjP h ha0 ha d hr har (p1bz13Map (X := sphere3) hU P))).Rep v ζ := by
  subst hα; subst hU; exact hv φ ζ rfl fun _ => rfl

end ObjSa

/-- `ζ₀` is anti-linear along `U` when `M^* ζ₀` is so along `U ∘ M`. -/
lemma p1bvg_anti_of_pull {M : S2D} (hM : P1BvgHol M) {ζ ζ₀ : Form E2 sphere3}
    (e : ζ = zwPull M ζ₀) {U : S2 → S2}
    (h : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (U (M y)) y) (y : S2) :
    ζ₀ y ∈ sphere3.antiLinearForms jStd (U y) y := by
  have hi : zwPull M.symm (zwPull M ζ₀) = ζ₀ := p1bu1_pull_symm_pull _ _
  rw [← hi, ← e]
  refine zy_anti_pull jStd _ M.symm hM.symm ?_
  have h' := h (M.symm y)
  rw [M.apply_symm_apply] at h'
  exact h'

/-- The underlying map of an isomorphism from its values. -/
lemma p1bvg_symm_eq {X : NodalSurface 3} (f : X.Iso sphere3) (g : S2 → X.S)
    (h : ∀ y : S2, f.φ (g y) = y) (y : S2) : f.symm.φ y = g y := by
  change f.φ.symm y = _
  exact (congrArg f.φ.symm (h y)).symm.trans (f.φ.symm_apply_apply _)

/-- The pull-back along a map equal to `M`. -/
lemma p1bvg_pull_eq {g : S2 → S2} {M : S2D} (h : ∀ y, g y = M y) (ζ : Form E2 sphere3) :
    (fun y : S2 => (ζ (g y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y : E2 →L[ℝ] E2)) =
      zwPull M ζ := by
  have e : g = M := funext h
  subst e
  rfl

end Cast

/-! ## 2. The charts `N_{s,j}` -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) {s : Fin 3} {j : Fin nN}
  {x : (p1gbΨ D In h322 (.N s j)).O}

/-- `M_a ∘ Θ_a = M_{W(a)}`. -/
lemma p1bvg_Mh_N (s : Fin 3) (a : ℂ) : p1bvtMh a (p1nsTh s a) = p1nsMW s a :=
  Diffeomorph.ext fun y => by
    change t4kM a ((t4kM a).symm (p1nsMW s a y)) = _
    exact (t4kM a).apply_symm_apply _

lemma p1bvg_mem_N (ha0 : x.down.1.1 ≠ 0) : x.down.1.1 ∈ t4kΛ :=
  ⟨ha0, saA1_half D.hG ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
        isCutoff_stdCutoff).1 x.down.2).1⟩

/-- The identification of the domain is `M_{W(a)}⁻¹`. -/
lemma p1bvg_iso_N (ha0 : x.down.1.1 ≠ 0) (φ : (p1bvObN In h322 s j x ha0).dom.Iso sphere3)
    (y : S2) : φ.symm.φ y = p1bvtMh x.down.1.1 (p1nsTh s x.down.1.1) y := by
  have ha := (p1bvg_mem_N In h322 ha0).2
  rw [p1bvg_Mh_N]
  refine p1bvg_symm_eq φ (fun y => p1nsMW s x.down.1.1 y) (fun y => ?_) y
  have h := p1nst_domIso_apply (w := nodeSa_marked x.down.1.1 ∘ p1NLab s)
    (p1nstW s x.down.1.1 ha0 ha) (p1Pt_p1nstW s ha0 ha) φ (p1nsMW s x.down.1.1 y)
  refine h.trans ?_
  rw [p1nsMW_apply, p1nsW_eq s ⟨ha0, ha⟩]
  exact p1MobInv_p1Mob _ _

lemma p1bvg_dom_N (ha0 : x.down.1.1 ≠ 0) :
    Nonempty ((p1bz7Ob D (.N s j) x).dom.Iso sphere3) := by
  rw [p1bv_ob_N In h322 s j x ha0]
  exact ⟨p1nstDomIso (w := nodeSa_marked x.down.1.1 ∘ p1NLab s) _
    (p1Pt_p1nstW s ha0 (p1bvg_mem_N In h322 ha0).2)⟩

variable (s j) (hrN : D.rN s j ≤ p1bzRadF NF)

/-- **The data of the glued points of `N_{s,j}`.** -/
theorem p1bvg_pt_N (ha0 : x.down.1.1 ≠ 0) (h1 : ∀ o, NF.C.A.s0 o = 1)
    (hs : ‖x.down.1.1‖ < ntSpA1 NF.C) :
    ∃ E Fm An₀, P1bvgPt (X := sphTree2.X) (Y := ntFib NF.C) (p1bvgRpN NF.C)
      (IsAntiOff jStd sphTree2.X ntCentre2.fold) (fun F => F) (fun F => F)
      (fun w => p1b3Rho NF.C (fun _ => x.down.1.1) 0 w) (D.cN s j) x.down.1.1
      (p1nsTh s x.down.1.1) (p1bvEtaN In h322 s j x) (p1bz7Ob D (.N s j) x)
      (fun v : (p1gb10B NF In h322 s j).rep.L x => (v.1.down : (ntFib NF.C) 0))
      (p1bz12N NF In h322 s j hrN x).Rep E Fm An₀ := by
  have ha := p1bvg_mem_N In h322 ha0
  have hob := p1bv_ob_N In h322 s j x ha0
  have hu : ∀ z : S2, (p1bvObN In h322 s j x ha0).u z =
      p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) z := fun z =>
    (congrFun (p1bv_hu_N In h322 s j x ha) z).symm
  refine ⟨_, _, _, p1bvg_pt_one NF.C ha (p1bu1_holo_Th s _) h1 hs (p1bvg_dom_N In h322 ha0)
    (fun φ y => ?_) (fun φ v ζ hv => ?_) fun φ v ζ hz hv => ?_⟩
  · obtain ⟨φ₀, h⟩ := p1bvg_cast_u hob φ
    rw [h y]
    refine (congrArg _ (p1bvg_iso_N In h322 ha0 φ₀ y)).trans ((hu _).trans ?_)
    change p1Mob (D.cN s j) (p1bu1G x.down.1.1 (p1bvEtaN In h322 s j x)
      ((t4kM x.down.1.1).symm (t4kM x.down.1.1 (p1nsTh s x.down.1.1 y)))) = _
    rw [(t4kM x.down.1.1).symm_apply_apply]
  · rw [p1bz12N, dif_neg ha0] at hv
    obtain ⟨φ₀, ζ₀, h, e⟩ := p1bvg_cast_out hob
      (by rw [p1bv_ob_N In h322 s j x ha0]) _ hv φ
    have h' := (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x ha)
      (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x ha)) _ v ζ₀).1 h
    exact ⟨ζ₀, h'.1, h'.2, e.trans (p1bvg_pull_eq (p1bvg_iso_N In h322 ha0 φ₀) ζ₀)⟩
  · rw [p1bz12N, dif_neg ha0]
    refine p1bvg_cast_into hob (by rw [p1bv_ob_N In h322 s j x ha0]) _ φ fun φ₀ ζ₀ e hφ => ?_
    have e' : (φ.symm.pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1bvtMh x.down.1.1 (p1nsTh s x.down.1.1)) ζ₀ :=
      e.trans (p1bvg_pull_eq (p1bvg_iso_N In h322 ha0 φ₀) ζ₀)
    have hz₀ := p1bvg_anti_of_pull (p1bvtMh_holo (p1bu1_holo_Th s x.down.1.1)) e'
      (U := p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j))) fun y => by
        have h := hz y
        have hy := (hφ y).trans
          ((congrArg _ (p1bvg_iso_N In h322 ha0 φ₀ y)).trans (hu _))
        exact (congrArg (fun q : S2 => (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
          sphere3.antiLinearForms jStd q y) hy).mp h
    refine (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x ha)
      (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x ha)) _ v _).2
      ⟨hz₀, hv _ hz₀ e'.symm⟩

end N

/-! ## 3. The charts `T_j` -/

section T

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) {j : Fin nT}
  {x : (p1gbΨ D In h322 (.T j)).O}

lemma p1bvg_mem_T (ha0 : p1bvTa In h322 j x ≠ 0) : p1bvTa In h322 j x ∈ t4kΛ :=
  ⟨ha0, p1bwT_half In h322 j x⟩

/-- The normalization `Θ_T` is holomorphic. -/
lemma p1bvg_hol_T (ha0 : p1bvTa In h322 j x ≠ 0) : P1BvgHol (p1bvTΘ In h322 j x) :=
  p1bvThT_holo _ (p1bvg_mem_T In h322 ha0) _

/-- The identification of the domain is `(M_a ∘ Θ_T)⁻¹`. -/
lemma p1bvg_iso_T (ha0 : p1bvTa In h322 j x ≠ 0)
    (φ : ((p1bvObT In h322 j x ha0).dom.forgetMarked p1TripLab).Iso sphere3) (y : S2) :
    φ.symm.φ y = p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x) y := by
  have ha := p1to_half (p1bvTX In h322 j x)
  have hl := p1tuLam (D.hΛT j) (p1t1In x.down)
  set M := p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x) with hM
  refine p1bvg_symm_eq φ (fun y => M y) (fun y => ?_) y
  have h := p1nst_domIso_apply
    (w := fun i => (p1TripDomSaF (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
      ha0 ha hl).marked i)
    (hw := (p1TripDomSaF (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
      ha0 ha hl).marked.injective)
    (p1tstW (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1) ha0 ha hl)
    (p1Pt_p1tstW ha0 ha hl) φ (M y)
  refine h.trans ?_
  have e : M y = p1Mob (p1tstW (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
      ha0 ha hl) y := (p1tst_W_eq ha0 ha hl y).symm
  rw [e]
  exact p1MobInv_p1Mob _ _

lemma p1bvg_dom_T (ha0 : p1bvTa In h322 j x ≠ 0) :
    Nonempty ((p1bz7Ob D (.T j) x).dom.Iso sphere3) := by
  have ha := p1to_half (p1bvTX In h322 j x)
  have hl := p1tuLam (D.hΛT j) (p1t1In x.down)
  have h : Nonempty (((p1bvObT In h322 j x ha0).dom.forgetMarked p1TripLab).Iso sphere3) :=
    ⟨p1nstDomIso
      (w := fun i => (p1TripDomSaF (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
        ha0 ha hl).marked i)
      (hw := (p1TripDomSaF (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1)
        ha0 ha hl).marked.injective)
      (p1tstW (p1bvTa In h322 j x) (D.lT j) (D.κT j + x.down.1.1.1) ha0 ha hl)
      (p1Pt_p1tstW ha0 ha hl)⟩
  rw [← p1bvObT_eq In h322 ha0] at h
  exact h

variable (j) (hrT : D.rT j ≤ p1bwTRad TF)

/-- **The data of the glued points of `T_j`.** -/
theorem p1bvg_pt_T (ha0 : p1bvTa In h322 j x ≠ 0) (h1 : ∀ o, D.CT.A.s0 o = 1)
    (hs : ‖p1bvTa In h322 j x‖ < ntSpA1 D.CT) :
    ∃ E Fm An₀, P1bvgPt (X := sphTree2.X) (Y := ntFib D.CT) (p1bvgRpN D.CT)
      (IsAntiOff jStd sphTree2.X ntCentre2.fold) (fun F => F) (fun F => F)
      (fun w => p1b3Rho D.CT (fun _ => p1bvTa In h322 j x) 0 w) (D.cT j) (p1bvTa In h322 j x)
      (p1bvTΘ In h322 j x) (ntKEta D.CT x.down.1.2) (p1bz7Ob D (.T j) x)
      (fun v : (p1bcTB TF In h322 j).rep.L x => (v.1.down : (ntFib D.CT) 0))
      (p1bz13T TF In h322 j hrT x).Rep E Fm An₀ := by
  have ha := p1bvg_mem_T In h322 ha0
  have hob := p1bvObT_eq In h322 ha0
  have hU := p1bz13T_u In h322 j x ha
  refine ⟨_, _, _, p1bvg_pt_one D.CT ha (p1bvg_hol_T In h322 ha0) h1 hs (p1bvg_dom_T In h322 ha0)
    (fun φ y => ?_) (fun φ v ζ hv => ?_) fun φ v ζ hz hv => ?_⟩
  · obtain ⟨φ₀, h⟩ := p1bvg_forget_u hob φ
    refine (h y).trans ((congrArg _ (p1bvg_iso_T In h322 ha0 φ₀ y)).trans
      ((congrFun hU _).trans ?_))
    change p1Mob (D.cT j) (p1bu1G (p1bvTa In h322 j x) (ntKEta D.CT x.down.1.2)
      ((t4kM (p1bvTa In h322 j x)).symm (t4kM (p1bvTa In h322 j x)
        (p1bvTΘ In h322 j x y)))) = _
    rw [(t4kM (p1bvTa In h322 j x)).symm_apply_apply]
  · have h1 := (p1bvT_rep_ne TF In h322 hrT ha0 v ζ).1 hv
    rw [p1bvTP_eq] at h1
    obtain ⟨φ₀, ζ₀, h, e⟩ := p1bvg_obj_out _ ha0 _ _ _ hob hU _ h1 φ
    have h' := (p1bvTe_rep TF In h322 hrT ha v ζ₀).1 h
    exact ⟨ζ₀, h'.1, h'.2, e.trans (p1bvg_pull_eq (p1bvg_iso_T In h322 ha0 φ₀) ζ₀)⟩
  · refine (p1bvT_rep_ne TF In h322 hrT ha0 v _).2 ?_
    rw [p1bvTP_eq]
    refine p1bvg_obj_into _ ha0 _ _ _ hob hU _ φ fun φ₀ ζ₀ e hφ => ?_
    have e' : (φ.symm.pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1bvtMh (p1bvTa In h322 j x) (p1bvTΘ In h322 j x)) ζ₀ :=
      e.trans (p1bvg_pull_eq (p1bvg_iso_T In h322 ha0 φ₀) ζ₀)
    have hz₀ := p1bvg_anti_of_pull (p1bvtMh_holo (p1bvg_hol_T In h322 ha0)) e'
      (U := p1bvTU In h322 j x) fun y => by
        have h := hz y
        have hy := (hφ y).trans (congrArg _ (p1bvg_iso_T In h322 ha0 φ₀ y))
        exact (congrArg (fun q : S2 => (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
          sphere3.antiLinearForms jStd q y) hy).mp h
    exact (p1bvTe_rep TF In h322 hrT ha v _).2 ⟨hz₀, hv _ hz₀ e'.symm⟩

end T

/-! ## 4. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}

/-- The identification of the domain is `M_{W(a₂)}⁻¹`. -/
lemma p1bvg_iso_C (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    (φ : ((p1bvObC In h322 h1 h2).dom.forgetMarked (p1cdLab (p1cdTau s))).Iso sphere3) (y : S2) :
    φ.symm.φ y = p1bvWC (p1cdTau s) x.down.1.1.2 y := by
  set M := p1bvWC (p1cdTau s) x.down.1.1.2 with hM
  have g1 := p1co_half₁ (p1cuPt x.down)
  have g2 := p1co_half₂ (p1cuPt x.down)
  refine p1bvg_symm_eq φ (fun y => M y) (fun y => ?_) y
  have h := p1nst_domIso_apply
    (w := p1cdW (nodeSa_c x.down.1.1.1) (nodeSa_c x.down.1.1.2) ∘ p1cdLab (p1cdTau s))
    (hw := (p1cdW_injective (p1cdPar_c h1 g1) (p1cdPar_c h2 g2)).comp
      (p1cdLab (p1cdTau s)).injective)
    (p1cstW (p1cdTau s) h1 g1 h2 g2) (p1Pt_p1cstWc _ _ _) φ (M y)
  refine h.trans ?_
  have e : M y = p1Mob (p1cstW (p1cdTau s) h1 g1 h2 g2) y :=
    congrArg (fun W : p1Conf3 => p1Mob W y) (p1cstW_eq_csW (p1cdTau s) h1 g1 h2 g2).symm
  rw [e]
  exact p1MobInv_p1Mob _ _

lemma p1bvg_dom_C (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    Nonempty ((p1bz7Ob D (.C s j) x).dom.Iso sphere3) := by
  have g1 := p1co_half₁ (p1cuPt x.down)
  have g2 := p1co_half₂ (p1cuPt x.down)
  have h : Nonempty (((p1bvObC In h322 h1 h2).dom.forgetMarked
      (p1cdLab (p1cdTau s))).Iso sphere3) :=
    ⟨p1nstDomIso
      (w := p1cdW (nodeSa_c x.down.1.1.1) (nodeSa_c x.down.1.1.2) ∘ p1cdLab (p1cdTau s))
      (hw := (p1cdW_injective (p1cdPar_c h1 g1) (p1cdPar_c h2 g2)).comp
        (p1cdLab (p1cdTau s)).injective)
      (p1cstW (p1cdTau s) h1 g1 h2 g2) (p1Pt_p1cstWc _ _ _)⟩
  rw [← p1bvObC_eq In h322 h1 h2] at h
  exact h

variable (s j)

/-- **The data of the points of `C_{s,j}` with both gluing parameters `≠ 0`.** -/
theorem p1bvg_pt_C (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    (hη : ∀ y, IsUnit (p1byLg (ntKEta D.CC x.down.1.2) y))
    (hW : P1BvgHol (p1bvWC (p1cdTau s) x.down.1.1.2)) :
    ∃ E Fm An₀, P1bvgPt (X := chain3.X) (Y := ntFib D.CC) (p1bvgRpC D.CC)
      (IsAntiOff jStd chain3.X ntCentre3.fold) (p1bvcDn x.down.1.1.2) (p1bvcUp x.down.1.1.2)
      (fun w => (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)).P x.down.1.1 0 w) (D.κC s j)
      x.down.1.1.1 (p1bvThC (p1cdTau s) x.down.1.1.1 x.down.1.1.2)
      (p1bvcEta x.down.1.1.2 (ntKEta D.CC x.down.1.2)) (p1bz7Ob D (.C s j) x)
      (fun v : (p1bcCB CF In h322 s j).rep.L x => (v.1.down : (ntFib D.CC) 0))
      (p1byAt11 CF In h322 hrC s j x h1 h2).Rep E Fm An₀ := by
  have ha₁ : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1co_half₁ (p1cuPt x.down)⟩
  have ha₂ : x.down.1.1.2 ∈ t4kΛ := ⟨h2, p1co_half₂ (p1cuPt x.down)⟩
  have hob := p1bvObC_eq In h322 h1 h2
  have hU := p1bvCP_u In h322 h1 h2
  refine ⟨_, _, _, p1bvg_pt_two D.CC ha₁ ha₂ hη hW (p1bvg_dom_C In h322 h1 h2)
    (fun φ y => ?_) (fun φ v ζ hv => ?_) (fun φ v ζ hz hv => ?_)
    fun F w hw => p1bv_rho_C hη ha₁ ha₂ hw⟩
  · obtain ⟨φ₀, h⟩ := p1bvg_forget_u hob φ
    exact (h y).trans ((congrArg _ (p1bvg_iso_C In h322 h1 h2 φ₀ y)).trans (congrFun hU _))
  · rw [p1bvCP_eq] at hv
    obtain ⟨φ₀, ζ₀, h, e⟩ := p1bvg_forget_out hob hU _ hv φ
    have h' := (p1bvCP_rep CF In h322 hrC ha₁ ha₂ v ζ₀).1 h
    exact ⟨ζ₀, h'.1, h'.2, e.trans (p1bvg_pull_eq (p1bvg_iso_C In h322 h1 h2 φ₀) ζ₀)⟩
  · rw [p1bvCP_eq]
    refine p1bvg_forget_into hob hU _ φ fun φ₀ ζ₀ e hφ => ?_
    have e' : (φ.symm.pullbackForm ζ : Form E2 sphere3) =
        zwPull (p1bvWC (p1cdTau s) x.down.1.1.2) ζ₀ :=
      e.trans (p1bvg_pull_eq (p1bvg_iso_C In h322 h1 h2 φ₀) ζ₀)
    have hz₀ : P1bvcAnti (D.κC s j) x.down.1.1.1 x.down.1.1.2 (ntKEta D.CC x.down.1.2) ζ₀ :=
      p1bvg_anti_of_pull hW e' fun y => by
        have h := hz y
        have hy := (hφ y).trans
          ((congrArg _ (p1bvg_iso_C In h322 h1 h2 φ₀ y)).trans (congrFun hU _))
        exact (congrArg (fun q : S2 => (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
          sphere3.antiLinearForms jStd q y) hy).mp h
    exact (p1bvCP_rep CF In h322 hrC ha₁ ha₂ v _).2 ⟨hz₀, hv _ hz₀ e'.symm⟩

end C

end GWMemoir
