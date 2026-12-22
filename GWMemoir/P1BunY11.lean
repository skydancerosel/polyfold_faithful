import GWMemoir.P1BunY9
import GWMemoir.P1BunT36
import GWMemoir.P1NN118

/-!
# The fibre maps between two ghost-bubble charts from the fibre maps along one lift

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the morphisms
of `W` are `ξ' ↦ ξ' ∘ Tφ`), Theorem 2.57 (p. 58), Proposition 3.39 (p. 94) and §4 (pp. 101–121).

Let `q = (a, η)` be a parameter of the ghost-bubble chart with centre `c` and `w` a vector of the
fibre of the tree chart.  `w` represents a form `ζ` along the stable map of `(c, q)` as in
`GWMemoir.p1bz12N`; these realisations make sense for every centre `c`, not only for the centres of
a covering family.  The relation `P1byRel` between `(c, q, w)` and `(c', q', w')` says that the
stable maps are isomorphic by a Möbius map `μ` and that `w'` represents `μ_* ζ` when `w` represents
`ζ`.  It is transitive, so the fibre maps along the two lifts of `GWMemoir.p1ng1_transition_NN`
compose, and for two charts of a family it is the condition `P1Bz7Real.Geo`.

## Main results

* `P1byRepN`, `P1byRepZ`: the forms represented by `w` over `a ≠ 0` and over `a = 0`;
* `P1byRel`, **`P1byRel.trans`**;
* **`p1by_geo_of_rel`**: a map with `P1byRel` on the fibres is geometric.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The realisations for every centre -/

section Rep

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "QD" => (((ScBanach.const ℂ).prod EUD) 0)
set_option hygiene false in
local notation "ηD" => p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- **`w` represents `ζ` along the glued stable map of `(c, q)`**, `a ≠ 0`. -/
def P1byRepN (c : p1Conf3) (q : QD) (w : (ntFib NF.C) 0) (ζ : Form E2 sphere3) : Prop :=
  ∃ ha : q.1 ∈ t4kΛ,
    (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (p1bz12U q.1 (ηD q.2) (p1MobAut c) y) y) ∧
    IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
      ((p1bu1TrN ha (ηD q.2) (p1bu1_hU _)).B (p1bz12Pl (ηD q.2) (p1MobAut c) q.1 ζ) :
        Form E2 sphTree2.X) w.1

/-- `𝓛(z) = dM_c Γ(ex(u₀(z), η z), u₀(z))` on two spheres. -/
def p1byLZ (c : p1Conf3) (x : (EUD) 0) (z : sphTree2.X.S) : E2 →L[ℝ] E2 :=
  ((p1MobAut c).d (NF.C.L.ex ⟨ntCentre2.fold z, ntKEta NF.C (p1gb10ι NF 0 x) z⟩)).comp
    (NF.C.L.transport jStd (ntCentre2.fold z) (ntKEta NF.C (p1gb10ι NF 0 x) z))

/-- **`w` represents `ζ` along the nodal stable map of `(c, (0, x))`**: `𝓛⁻¹ ζ` is represented. -/
def P1byRepZ (c : p1Conf3) (x : (EUD) 0) (w : (ntFib NF.C) 0) (ζ : Form E2 sphTree2.X) : Prop :=
  (∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd (p1nnU0 (hA := D.hA) (hD := D.hDN) c x z) z) ∧
    ∀ Ki : sphTree2.X.S → E2 →L[ℝ] E2,
      (∀ z, (p1byLZ NF c x z).comp (Ki z) = ContinuousLinearMap.id ℝ E2) →
      (∀ z, (Ki z).comp (p1byLZ NF c x z) = ContinuousLinearMap.id ℝ E2) →
      IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
        (fun z => (Ki z).comp (ζ z)) w.1

/-- **The relation of the fibre maps**: the stable maps are isomorphic and `w'` represents the
push-forward of every form which `w` represents. -/
def P1byRel (c c' : p1Conf3) (q : QD) (w : (ntFib NF.C) 0) (q' : QD) (w' : (ntFib NF.C) 0) :
    Prop :=
  (q.1 = 0 → q'.1 = 0 ∧ ∃ (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2),
    P1ng1Rel0 D.hA D.hDN c c' q.2 q'.2 Q hQ0 hQ2 ∧
    ∀ ζ, P1byRepZ NF c q.2 w ζ →
      P1byRepZ NF c' q'.2 w' ((p1nnDom 0 Q hQ0 hQ2).pullbackForm ζ)) ∧
  (q.1 ≠ 0 → q'.1 ≠ 0 ∧ ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
    p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c q'.1)) ∧
    (∀ y, p1nnUSa (hA := D.hA) (hD := D.hDN) c' stdCutoff q'.1 q'.2 (p1nnMu p hp0 hp2 y) =
      p1nnUSa (hA := D.hA) (hD := D.hDN) c stdCutoff q.1 q.2 y) ∧
    ∀ ζ, P1byRepN NF c q w ζ →
      P1byRepN NF c' q' w' (zwPull (p1nnMuD p hp0 hp2).symm ζ))

variable {NF}

/-- **The relation is transitive.** -/
theorem P1byRel.trans {c₁ c₂ c₃ : p1Conf3} {q₁ q₂ q₃ : QD} {w₁ w₂ w₃ : (ntFib NF.C) 0}
    (H : P1byRel NF c₁ c₂ q₁ w₁ q₂ w₂) (H' : P1byRel NF c₂ c₃ q₂ w₂ q₃ w₃) :
    P1byRel NF c₁ c₃ q₁ w₁ q₃ w₃ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h2, Q, a0, a2, K, R⟩ := H.1 h
    obtain ⟨h3, Q', b0, b2, K', R'⟩ := H'.1 h2
    refine ⟨h3, p1nnMu Q a0 a2 Q', p1ng1_mu_ne0 a0 a2 b0, p1ng1_mu_ne2 a0 a2 b2,
      ⟨fun y => by rw [K'.1, K.1, p1ng1_mu_comp a0 a2 b0 b2], fun y => by rw [K'.2, K.2]⟩,
      fun ζ hζ => ?_⟩
    have h := R' _ (R ζ hζ)
    have e1 := (NodalSurface.Iso.pullbackForm_trans (p1nnDom 0 Q' b0 b2) (p1nnDom 0 Q a0 a2)
      (E := E2) ζ).symm
    have e2 : ((p1nnDom 0 Q' b0 b2).trans (p1nnDom 0 Q a0 a2)).φ =
        (p1nnDom 0 (p1nnMu Q a0 a2 Q') (p1ng1_mu_ne0 a0 a2 b0) (p1ng1_mu_ne2 a0 a2 b2)).φ := by
      refine Diffeomorph.ext fun y => ?_
      rcases y with y | y
      · exact congrArg Sum.inl (p1ng1_mu_comp a0 a2 b0 b2 y)
      · rfl
    have e3 : ((p1nnDom 0 Q' b0 b2).trans (p1nnDom 0 Q a0 a2)).pullbackForm ζ =
        (p1nnDom 0 (p1nnMu Q a0 a2 Q') (p1ng1_mu_ne0 a0 a2 b0)
          (p1ng1_mu_ne2 a0 a2 b2)).pullbackForm ζ :=
      congrArg (fun φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) twoSpheres.S twoSpheres.S ∞ =>
        fun x => (ζ (φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ x : E2 →L[ℝ] E2)) e2
    exact (e1.trans e3) ▸ h
  · obtain ⟨h2, p, a0, a2, k, K, R⟩ := H.2 h
    obtain ⟨h3, p', b0, b2, k', K', R'⟩ := H'.2 h2
    refine ⟨h3, p1nnMu p' b0 b2 p, p1ng1_mu_ne0 b0 b2 a0, p1ng1_mu_ne2 b0 b2 a2, ?_,
      fun y => ?_, fun ζ hζ => ?_⟩
    · rw [← p1ng1_mu_comp b0 b2 a0 a2, k, k']
    · rw [← p1ng1_mu_comp b0 b2 a0 a2, K', K]
    · have h := R' _ (R ζ hζ)
      rw [← zwPull_trans] at h
      have e : (p1nnMuD p' b0 b2).symm.trans (p1nnMuD p a0 a2).symm =
          (p1nnMuD (p1nnMu p' b0 b2 p) (p1ng1_mu_ne0 b0 b2 a0) (p1ng1_mu_ne2 b0 b2 a2)).symm := by
        have e' : (p1nnMuD p a0 a2).trans (p1nnMuD p' b0 b2) =
            p1nnMuD (p1nnMu p' b0 b2 p) (p1ng1_mu_ne0 b0 b2 a0) (p1ng1_mu_ne2 b0 b2 a2) :=
          Diffeomorph.ext fun y => p1ng1_mu_comp b0 b2 a0 a2 y
        rw [← e']
        rfl
      rwa [e] at h

end Rep

/-! ## 2. The realisation of the nodal charts -/

section Real

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- The object of `N_{s,j}` at `(0, η)`. -/
abbrev p1byOb0 (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O) :
    StableMap omS2 3 3 D.d := p1NZeroObjO s (D.hRN s j).zero le_rfl x.down.2

/-- The inverse of an invertible map is unique. -/
lemma p1by_inv_unique {L K K' : E2 →L[ℝ] E2} (h : K.comp L = ContinuousLinearMap.id ℝ E2)
    (h' : L.comp K' = ContinuousLinearMap.id ℝ E2) : K = K' := by
  have e := congrArg (fun T : E2 →L[ℝ] E2 => T.comp K') h
  simp only [ContinuousLinearMap.comp_assoc, h', ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id] at e
  exact e

/-- The forms do not change along equal maps. -/
lemma p1by_cast_map {L : Type 1} {g₀ : L} {J : L → L} {m : ℕ} {X : NodalSurface m}
    {u u' : X.S → S2} (h : u = u') (e : P1Bz10At L g₀ J X u = P1Bz10At L g₀ J X u')
    (P : P1Bz10At L g₀ J X u') (v : L) (ζ : Form E2 X) : (Eq.mpr e P).Rep v ζ ↔ P.Rep v ζ := by
  subst h; rfl

/-- **`p1bz10N0` in terms of `P1byRepZ`.** -/
theorem p1by_rep_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bzRadF NF) :
    ∃ (P : P1Bz10At ((p1gb10B NF In h322 s j).rep.L x) (p1gb10g NF In h322 s j x)
        (p1bz12J NF In h322 s j x) (p1byOb0 In h322 s j x).dom (p1byOb0 In h322 s j x).u)
      (e : _ = _), p1bz10N0 NF In h322 s j x ha0 hr = Eq.mpr e P ∧
        ∀ v ζ, P.Rep v ζ ↔ P1byRepZ NF (D.cN s j) x.down.1.2 v.1.down ζ := by
  have hu : (p1byOb0 In h322 s j x).u = (p1MobAut (D.cN s j)).φ ∘ ntExp ntCentre2 NF.C.L
      (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) := by
    have h1 : ntExp ntCentre2 NF.C.L (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) =
        p1NPre p1NLoc (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) :=
      (ntbg_exp_two NF.C (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2))).trans (by rw [NF.hL])
    rw [h1]
    change p1NMap0 p1NLoc (D.cN s j)
      (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) = _
    rw [p1bz_kEta NF]
    rfl
  have hob : P1Bz10At ((p1gb10B NF In h322 s j).rep.L x) (p1gb10g NF In h322 s j x)
      (p1bz12J NF In h322 s j x) (p1bz7Ob D (.N s j) x).dom (p1bz7Ob D (.N s j) x).u =
      P1Bz10At ((p1gb10B NF In h322 s j).rep.L x) (p1gb10g NF In h322 s j x)
        (p1bz12J NF In h322 s j x) (p1byOb0 In h322 s j x).dom (p1byOb0 In h322 s j x).u := by
    rw [show p1bz7Ob D (.N s j) x = p1byOb0 In h322 s j x from p1bz_obj_zero In h322 s j x ha0]
  refine ⟨_, hob, rfl, fun v ζ => ?_⟩
  dsimp only
  refine (p1by_cast_map (X := (p1byOb0 In h322 s j x).dom) hu _ _ v ζ).trans ?_
  have hanti : (∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd ((p1MobAut (D.cN s j)).φ
      (ntExp ntCentre2 NF.C.L (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) z)) z) ↔
      ∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd
        (p1nnU0 (hA := D.hA) (hD := D.hDN) (D.cN s j) x.down.1.2 z) z :=
    forall_congr' fun z => by
      have h : (p1nnU0 (hA := D.hA) (hD := D.hDN) (D.cN s j) x.down.1.2 z) = _ := congrFun hu z
      rw [h]; rfl
  have hyr : ‖p1gb10ι NF 0 x.down.1.2‖ < p1bzRadF NF := by rw [p1bz_norm]; exact hr
  have Hu := (p1bzRad_spec NF.C NF.hL NF.hs0 hyr).1.unit
  refine and_congr hanti ⟨fun h Ki h1 h2 => ?_, fun h => ?_⟩
  · convert h using 3 with z
    exact p1by_inv_unique (h2 z) (Classical.choose_spec
      (p1bz10_tr (p1MobAut (D.cN s j)) NF.C.L (ntCentre2.fold z)
        (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) z) (Hu z))).1
  · exact h _ (fun z => (Classical.choose_spec
      (p1bz10_tr (p1MobAut (D.cN s j)) NF.C.L (ntCentre2.fold z)
        (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) z) (Hu z))).1) fun z => (Classical.choose_spec
      (p1bz10_tr (p1MobAut (D.cN s j)) NF.C.L (ntCentre2.fold z)
        (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) z) (Hu z))).2

/-! ## 3. Geometric maps -/

variable {In h322}

/-- An isomorphism between the objects over `a, a' ≠ 0` is determined by the chart data. -/
lemma p1by_iso_unique {i : P1GIdx nN nT nC} {x : (p1gbΨ D In h322 i).O}
    {α β : StableMap omS2 3 3 D.d} (h : p1bz7Ob D i x = α) (f g : α.Iso β) : f = g := by
  subst h
  have e := p1g2_haut D _ ((p1g2Psi D i).obj x).2 (f.trans g.symm)
  have h1 : ∀ y, g.symm.φ.φ (f.φ.φ y) = y := fun y =>
    congrArg (fun k : StableMap.Iso _ _ => k.φ.φ y) e
  have h2 : ∀ y, f.φ.φ y = g.φ.φ y := fun y => by
    have h := congrArg g.φ.φ (h1 y)
    exact (g.φ.φ.apply_symm_apply _).symm.trans h
  exact StableMap.Iso.ext h2

/-- **A map with the relation `P1byRel` on the fibres is geometric.** -/
theorem p1by_geo_of_rel (s : Fin 3) {j j' : Fin nN} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
    {x : (p1gbΨ D In h322 (.N s j)).O} {y : (p1gbΨ D In h322 (.N s j')).O}
    {v : (p1gb10B NF In h322 s j).rep.L x} {v' : (p1gb10B NF In h322 s j').rep.L y}
    (H : P1byRel NF (D.cN s j) (D.cN s j') x.down.1 v.1.down y.down.1 v'.1.down)
    (f : (p1bz7Ob D (.N s j) x).Iso (p1bz7Ob D (.N s j') y)) (ζ : Form E2 (p1bz7Ob D (.N s j) x).dom)
    (hv : (p1bz12N NF In h322 s j (hrN s j) x).Rep v ζ) :
    (p1bz12N NF In h322 s j' (hrN s j') y).Rep v' (f.symm.φ.pullbackForm ζ) := by
  by_cases ha : x.down.1.1 = 0
  · obtain ⟨ha', Q, hQ0, hQ2, hrel, HR⟩ := H.1 ha
    rw [p1bz12N, dif_pos ha] at hv
    rw [p1bz12N, dif_pos ha']
    obtain ⟨P, e, hP, hPr⟩ := p1by_rep_zero NF In h322 s j x ha _
    obtain ⟨P', e', hP', hPr'⟩ := p1by_rep_zero NF In h322 s j' y ha' _
    rw [hP] at hv
    rw [hP']
    obtain ⟨f₀, ζ₀, h, e₁⟩ := p1bv_cast_out (p1bz_obj_zero In h322 s j x ha) e P hv f
    refine (congrArg ((Eq.mpr e' P').Rep v') e₁).mpr ?_
    refine p1bv_cast_into (p1bz_obj_zero In h322 s j' y ha') e' P' (fun f₁ => ?_) f₀
    let g : (p1byOb0 In h322 s j x).Iso (p1byOb0 In h322 s j' y) :=
      ⟨(p1nnDom s Q hQ0 hQ2).symm, fun z => by
        have h1 := (show ∀ y', p1nnU0 (D.cN s j') y.down.1.2 y' =
            p1nnU0 (D.cN s j) x.down.1.2 ((p1nnDom s Q hQ0 hQ2).φ y') from fun y' => by
          rcases y' with y' | y'
          · exact hrel.1 y'
          · exact hrel.2 y') ((p1nnDom s Q hQ0 hQ2).φ.symm z)
        exact h1.trans (congrArg (p1nnU0 (D.cN s j) x.down.1.2)
          ((p1nnDom s Q hQ0 hQ2).apply_symm_apply z))⟩
    have hfg : f₁ = g := p1by_iso_unique (p1bz_obj_zero In h322 s j x ha) f₁ g
    subst hfg
    exact (hPr' v' _).2 (HR ζ₀ ((hPr v ζ₀).1 h))
  · obtain ⟨ha', p, hp0, hp2, hk, hrel, HR⟩ := H.2 ha
    have hax := saA1_half D.hG ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff).1 x.down.2).1
    have hay := saA1_half D.hG ((mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff).1 y.down.2).1
    rw [p1bz12N, dif_neg ha] at hv
    rw [p1bz12N, dif_neg ha']
    obtain ⟨f₀, ζ₀, h, e₁⟩ := p1bv_cast_out (p1bv_ob_N In h322 s j x ha)
      (by rw [p1bv_ob_N In h322 s j x ha]) _ hv f
    have h' := (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x ⟨ha, hax⟩)
      (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x ⟨ha, hax⟩)) _ v ζ₀).1 h
    refine (congrArg (P1Bz10At.Rep _ v') e₁).mpr ?_
    refine p1bv_cast_into (p1bv_ob_N In h322 s j' y ha') (by rw [p1bv_ob_N In h322 s j' y ha']) _
      (fun f₁ => ?_) f₀
    let g : (p1bvObN In h322 s j x ha).Iso (p1bvObN In h322 s j' y ha') :=
      ⟨p1nnDomSa s (ha0 := ha) (ha := hax) (ha0' := ha') (ha' := hay) hp0 hp2 hk, hrel⟩
    have hfg : f₁ = g := p1by_iso_unique (p1bv_ob_N In h322 s j x ha) f₁ g
    subst hfg
    exact (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j' y ⟨ha', hay⟩)
      (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j' y ⟨ha', hay⟩)) _ v' _).2
      (HR ζ₀ ⟨⟨ha, hax⟩, h'⟩).2

end Real

end GWMemoir
