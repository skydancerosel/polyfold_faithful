import GWMemoir.P1Hp7
import GWMemoir.P1Zb7

/-!
# The smooth chart of a family and the charts at smooth maps are comparable, with forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Proposition 3.39 (p. 98), for the smooth chart `(p, ξ) ↦ M_p ∘ ex_id(ξ)` of a family and the charts
`η ↦ ex(u, η)` at the smooth maps `u` of the class `[ℙ¹]`.

* `p1hp_sm_iso`: isomorphic objects of the two charts are the same map;
* `P1hpSm`: the relation between vectors and forms on the smooth chart;
* `p1hp_sm_half`: the fibre maps of `GWMemoir.p1hp_change` preserve the form represented;
* **`p1hp_loc_sm`**: the comparison, for all centres, weights and radii;
* **`p1hp_loc_all`**: with the nodal charts, every chart of a family of small size is comparable to
  every `p1hsB K hR`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The forms on the smooth chart -/

section Sm

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The relation between vectors and forms** at the point `x = (p, ξ)` of the smooth chart: `ζ`
is a `(0,1)`-form along `M_p ∘ ex_id(ξ)`, and `w` represents `(dM_p Γ_ξ)⁻¹ ζ`. -/
def P1hpSm (x : (p1g2Psi D .sm).O) (w : (s2FibSc jStd D.hAs D.δs D.h0s D.hmonos) 0)
    (ζ : Form E2 sphere3) : Prop :=
  (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
    (p1SmU D.hAs D.δs D.h0s D.hmonos x.1 x.2.down.1 y) y) ∧
  ∀ Ki : S2 → E2 →L[ℝ] E2,
    (∀ y, (p1bvLS x.1 (p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1) y).comp (Ki y) =
      ContinuousLinearMap.id ℝ E2) →
    IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos) (p1bu1Mz Ki ζ) w.1

variable {D}

lemma P1hpSm.uniq {x : (p1g2Psi D .sm).O} {w w' : (s2FibSc jStd D.hAs D.δs D.h0s D.hmonos) 0}
    {ζ : Form E2 sphere3} (h : P1hpSm D x w ζ) (h' : P1hpSm D x w' ζ) : w = w' := by
  obtain ⟨Ki, hK, -⟩ := p1bvg_exists_Ki x.1 (p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1)
  exact Subtype.ext ((h.2 Ki hK).unique (h'.2 Ki hK))

lemma p1hp_Ki_unique {p : p1Conf3} {ξ : Section E2 sphere3} {Ki Ki' : S2 → E2 →L[ℝ] E2}
    (h : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ y, (p1bvLS p ξ y).comp (Ki' y) = ContinuousLinearMap.id ℝ E2) : Ki = Ki' := by
  obtain ⟨K, -, hK⟩ := p1bvg_exists_Ki p ξ
  have key : ∀ {L : S2 → E2 →L[ℝ] E2},
      (∀ y, (p1bvLS p ξ y).comp (L y) = ContinuousLinearMap.id ℝ E2) → L = K := fun {L} hL =>
    funext fun y => by
      have h1 := congrArg (fun T => (K y).comp T) (hL y)
      beta_reduce at h1
      rw [← ContinuousLinearMap.comp_assoc, hK, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp] at h1
      exact h1
  rw [key h, key h']

/-- **Every vector represents a form.** -/
lemma P1hpSm.ex (x : (p1g2Psi D .sm).O) (w : (s2FibSc jStd D.hAs D.δs D.h0s D.hmonos) 0) :
    ∃ ζ, P1hpSm D x w ζ := by
  obtain ⟨ϖ, ha, hw⟩ := p1bz9_ex_form w.2
  let ξ := p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1
  obtain ⟨K, hK, hK'⟩ := p1bvg_exists_Ki x.1 ξ
  refine ⟨p1bvMl (fun y => p1bvLS x.1 ξ y) ϖ, fun y => ?_, fun Ki hKi => ?_⟩
  · refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
    have h1 : jStd.J (ncMU y) (ϖ y v) = -(ϖ y (jStdMap y v)) :=
      (NodalSurface.mem_antiLinearForms _ _).1 (ha y fun q hq => hq.elim) v
    have h2 : ∀ w, p1bvLS x.1 ξ y (jStd.J (ncMU y) w) =
        jStd.J (p1Mob x.1 (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) (p1bvLS x.1 ξ y w) := fun w =>
      congrArg (fun T : E2 →L[ℝ] E2 => T w)
        (p1bz10_tr_J (p1MobAut x.1) ncM_localAddition (ncMU y) (ξ y))
    change jStd.J _ (p1bvLS x.1 ξ y (ϖ y v)) = -(p1bvLS x.1 ξ y (ϖ y (jStdMap y v)))
    exact (h2 _).symm.trans ((congrArg _ h1).trans (map_neg _ _))
  · have e : p1bu1Mz Ki (p1bvMl (fun y => p1bvLS x.1 ξ y) ϖ) = ϖ := by
      rw [p1hp_Ki_unique hKi hK]
      refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
      exact congrArg (fun T : E2 →L[ℝ] E2 => T (ϖ y v)) (hK' y)
    exact (congrArg (fun r => IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s)
      (hmono := D.hmonos) r w.1) e).mpr hw

/-- **Isomorphic objects of the two charts are the same map.** -/
theorem p1hp_sm_iso {K : P1hsCen} {R : ℝ} {x : (p1g2Psi D .sm).O} {z : p1ggcO K.C.W R}
    (f : (p1zfo D .sm x).Iso (p1hsMap K R D.d z)) :
    (∀ y : S2, f.φ.φ y = y) ∧
      ∀ y : S2, p1SmU D.hAs D.δs D.h0s D.hmonos x.1 x.2.down.1 y = p1hsU K.C z.down.1 y := by
  have hid : ∀ y : S2, f.φ.φ y = y := p1sm_sphere3_iso_apply f.φ
  refine ⟨hid, fun y => ?_⟩
  have h1 := f.comm y
  have h2 : f.φ.φ y = y := hid y
  rw [h2] at h1
  exact h1.symm

/-- **The fibre maps preserve the form represented**, near a point of the smooth chart. -/
theorem p1hp_sm_half (K : P1hsCen) {R : ℝ} {q : (p1g2Psi D .sm).O} {q' : p1ggcO K.C.W R}
    (hi : Nonempty ((p1zfo D .sm q).Iso (p1hsMap K R D.d q'))) :
    ∃ G : Set ((parDom (E2 × E2 × E2) (p1H0 D.hAs D.δs D.h0s D.hmonos)) 0), IsOpen G ∧
      p1zfCrd q.1 q ∈ G ∧
      ∃ (Ao : (parDom (E2 × E2 × E2) (p1H0 D.hAs D.δs D.h0s D.hmonos)) 0 →
          (s2FibSc jStd D.hAs D.δs D.h0s D.hmonos) 0 →L[ℝ] (p1olbFb K.C) 0)
        (Bo : (parDom (E2 × E2 × E2) (p1H0 D.hAs D.δs D.h0s D.hmonos)) 0 →
          (p1olbFb K.C) 0 →L[ℝ] (s2FibSc jStd D.hAs D.δs D.h0s D.hmonos) 0),
        P1BvFib G Ao ∧ P1BvFib G Bo ∧
      ∀ (x : (p1g2Psi D .sm).O) (z : p1ggcO K.C.W R), x.1 ∈ (extChartAt p1I3 q.1).source →
        p1zfCrd q.1 x ∈ G → Nonempty ((p1zfo D .sm x).Iso (p1hsMap K R D.d z)) →
        ∀ ζ : Form E2 sphere3,
          (∀ w, P1hpSm D x w ζ →
            P1ollMod K.C z.down.1 (Ao (p1zfCrd q.1 x) w) (p1hsMap K R D.d z) ζ) ∧
          ∀ w, P1ollMod K.C z.down.1 w (p1hsMap K R D.d z) ζ →
            P1hpSm D x (Bo (p1zfCrd q.1 x) w) ζ := by
  have hsym : ∀ x : (p1g2Psi D .sm).O, x.1 ∈ (extChartAt p1I3 q.1).source →
      (extChartAt p1I3 q.1).symm (p1zfCrd q.1 x).1 = x.1 := fun x hx =>
    (extChartAt p1I3 q.1).left_inv hx
  have hqs : q.1 ∈ (extChartAt p1I3 q.1).source := mem_extChartAt_source (I := p1I3) q.1
  obtain ⟨G, hG, hq, Ao, Bo, hA, hB, H⟩ := p1hp_change K.C.hu K.C.hA K.C.δ K.C.h0 K.C.hmono
    D.hAs D.δs D.h0s D.hmonos q.1 (v₀ := p1zfCrd q.1 q) ((extChartAt p1I3 q.1).map_source hqs)
    fun y => by
      rw [hsym q hqs]
      exact (congrArg (· ∈ ncM_hemi (K.C.u y)) ((p1hp_sm_iso hi.some).2 y)).mpr (p1hsU_hemi _ _ _)
  refine ⟨G, hG, hq, Ao, Bo, hA, hB, fun x z hx hxG hiso ζ => ?_⟩
  obtain ⟨-, hu⟩ := p1hp_sm_iso hiso.some
  have H' := H _ hxG
  rw [hsym x hx] at H'
  let ξ := p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1
  obtain ⟨Ki, hK, hK'⟩ := p1bvg_exists_Ki x.1 ξ
  have hpl : ∀ (φ : sphere3.Iso sphere3) (ζ : Form E2 sphere3), φ.pullbackForm ζ = ζ :=
    fun φ ζ => NodalSurface.Iso.pullbackForm_of_eq_id φ (p1sm_sphere3_iso_apply φ) ζ
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨hc, hr⟩ := p1g20Sec_spec K.C z.down.1
    let η := p1g20Sec K.C z.down.1
    have he : ∀ y : S2, ncM_localAddition.ex ⟨K.C.u y, η y⟩ = p1hsU K.C z.down.1 y := fun y => rfl
    have ha : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
        (ncM_localAddition.ex ⟨K.C.u y, η y⟩) y := fun y => by
      rw [he, ← hu]; exact hw.1 y
    have h2 := (H' η (fun y => (hu y).trans (he y).symm) Ki hK ζ).1 (p1ollRd_anti ha) w
      (hw.2 Ki hK)
    let φ : (p1hsMap K R D.d z).dom.Iso sphere3 := NodalSurface.Iso.refl sphere3
    have e : (φ.symm.pullbackForm ζ : Form E2 sphere3) = ζ := hpl φ.symm ζ
    refine ⟨φ, η, hc, hr, fun y => rfl, fun y => ?_, ?_⟩
    · rw [e]; exact ha y
    · rw [e]; exact h2
  · obtain ⟨φ, η, hc, hr, he, ha, hw'⟩ := hw
    have e : (φ.symm.pullbackForm ζ : Form E2 sphere3) = ζ := hpl φ.symm ζ
    have hid : ∀ y : S2, φ.symm.φ y = y := p1sm_sphere3_iso_apply φ.symm
    have he' : ∀ y : S2, ncM_localAddition.ex ⟨K.C.u y, η y⟩ = p1hsU K.C z.down.1 y := fun y =>
      (he y).trans (congrArg (p1hsU K.C z.down.1) (hid y))
    rw [e] at hw' ha
    have ha' : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
        (p1SmU D.hAs D.δs D.h0s D.hmonos x.1 x.2.down.1 y) y := fun y => by
      have h := ha y
      rw [← he y, he' y, ← hu y] at h
      exact h
    refine ⟨ha', fun Ki' hKi' => ?_⟩
    rw [p1hp_Ki_unique hKi' hK]
    exact (H' η (fun y => (hu y).trans (he' y).symm) Ki hK ζ).2 (p1bvg_mz_anti hK hK' ha') w hw'

end Sm

/-! ## 2. The comparison -/

section Par

variable (W : ScBanach)

lemma p1hp_univ_retract : IsScRetract (parDom (E2 × E2 × E2) W) (univ ×ˢ univ)
    (univ ×ˢ univ) := by
  rw [univ_prod_univ]; exact isScRetract_univ _

end Par

section Loc

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X : P1zbFam} (hX : P1zbAdm σ X)
  (HX : P1zbIn X)

/-- The relation of the bundle chart in terms of `P1hpSm`. -/
theorem p1hp_sm_rep_iff (k : (p1zbW X HX .sm).K) (ζ : Form E2 sphere3) :
    (p1zbW X HX .sm).Rep k ζ ↔ P1hpSm X.F ((p1zbW X HX .sm).p k) k.1.2.2 ζ := by
  let x : (p1g2Psi X.F .sm).O := (p1zbW X HX .sm).p k
  obtain ⟨Ki, hK, -⟩ := p1bvg_exists_Ki x.1 (p1H0Sec X.F.hAs X.F.δs X.F.h0s X.F.hmonos
    x.2.down.1.1)
  have h := p1zb_sm_rep X.F HX.choose HX.choose_spec x
    ((p1gbBsm X.F HX.choose HX.choose_spec).fiber _ ⟨k, rfl⟩) ζ hK
  refine Iff.trans h ⟨fun h => ⟨h.1, fun K' hK' => ?_⟩, fun h => ⟨h.1, h.2 Ki hK⟩⟩
  rw [p1hp_Ki_unique hK' hK]
  exact h.2

include S hX in
/-- **The smooth chart of a family of small size and the charts at smooth maps are comparable**,
with forms. -/
theorem p1hp_loc_sm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1zbW X HX .sm) (p1hsB K hR p1zfd) := by
  intro q₀ q' hi
  let q : (p1g2Psi X.F .sm).O := q₀
  have aX := S.adm hX
  obtain ⟨V, τ, g, hVo, hqV, hqq, hiso, hd⟩ :=
    ((p1hs_loc_fam aX.charts K hR .sm).symm) q q' hi
  obtain ⟨G, hG, hqG, Ao, Bo, hA, hB, H⟩ := p1hp_sm_half (D := X.F) K (q := q) hi
  let WE : ScBanach := p1H0 X.F.hAs X.F.δs X.F.h0s X.F.hmonos
  let b : (p1g2Psi X.F .sm).O → ULift.{1} ((univ : Set (E2 × E2 × E2)) ×ˢ (univ : Set (WE 0)) :
      Set ((parDom (E2 × E2 × E2) WE) 0)) := fun x => ULift.up ⟨p1zfCrd q.1 x, trivial, trivial⟩
  let o₀ : ((univ : Set (E2 × E2 × E2)) ×ˢ (univ : Set (WE 0)) :
      Set ((parDom (E2 × E2 × E2) WE) 0)) := ⟨((0 : E2 × E2 × E2), (0 : WE 0)), trivial, trivial⟩
  set Dm : Set (p1g2Psi X.F .sm).O := p1zfDom X.F.rSm q.1 G with hDm
  have hDo : IsOpen Dm := isOpen_p1zfDom q.1 hG
  have hbD : (p1g2Psi X.F .sm).P.IsScSmoothOn (saUPolyR (p1hp_univ_retract WE) o₀) b Dm :=
    p1zf_sm_out X.F.rSm_pos (p1hp_univ_retract WE) o₀ q.1 hG (Ft := id)
      ((ScOperator.id _).isScSmooth (relOpen_of_isOpen hG).isScDomain) fun _ _ => rfl
  set U : Set (p1g2Psi X.F .sm).O := V ∩ Dm with hU
  have hUo : IsOpen U := hVo.inter hDo
  have hqU : q ∈ U := ⟨hqV, mem_extChartAt_source (I := p1I3) q.1, hqG⟩
  have hUV : U ⊆ V := inter_subset_left
  have hdU : (p1g2Psi X.F .sm).P.IsScDiffeoOn (p1ggcPoly K.C.W hR) τ g U (τ '' U) := by
    have h := hd.restrict hUo hUV
    rw [h.image_eq]; exact h
  have hb : (p1g2Psi X.F .sm).P.IsScSmoothOn (saUPolyR (p1hp_univ_retract WE) o₀) b U :=
    hbD.mono hUo inter_subset_right
  have hgl : ∀ x ∈ U, g (τ x) = x := fun x hx => hdU.left_inv x hx
  have hHx : ∀ x ∈ U, ∀ z, Nonempty ((p1zfo X.F .sm x).Iso (p1hsMap K R p1zfd z)) →
      ∀ ζ : Form E2 sphere3,
        (∀ w, P1hpSm X.F x w ζ →
          P1ollMod K.C z.down.1 (Ao (b x).down.1 w) (p1hsMap K R p1zfd z) ζ) ∧
        ∀ w, P1ollMod K.C z.down.1 w (p1hsMap K R p1zfd z) ζ →
          P1hpSm X.F x (Bo (b x).down.1 w) ζ := fun x hx z hz => H x z hx.2.1 hx.2.2 hz
  have h₁ : ∀ x ∈ U, ∀ w, Bo (b (g (τ x))).down.1 (Ao (b x).down.1 w) = w := fun x hx w => by
    rw [hgl x hx]
    obtain ⟨ζ, hζ⟩ := P1hpSm.ex x w
    have h := hHx x hx _ (hiso x (hUV hx)) ζ
    exact (h.2 _ (h.1 _ hζ)).uniq hζ
  have h₂ : ∀ x ∈ U, ∀ w, Ao (b x).down.1 (Bo (b (g (τ x))).down.1 w) = w := fun x hx w => by
    rw [hgl x hx]
    obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (p1hs_rep (K := K) (d := p1zfd) (τ x)) w
    have h := hHx x hx _ (hiso x (hUV hx)) ζ
    exact (h.1 _ (h.2 _ hζ)).uniq hζ
  let Θ : (p1zbW X HX .sm).K → (p1hsB K hR p1zfd).K :=
    p1hsTb (Ψ := p1g2Psi X.F .sm) (Ψ' := p1ollUni (p1ggcPoly K.C.W hR)) (E' := K.C.W)
      (fun x => Ao (b x).down.1) τ
  have hl : MBLocIso (p1zbW X HX .sm).B (p1hsB K hR p1zfd).B τ Θ U (τ '' U) :=
    p1hs_locIso_var (Ψ := p1g2Psi X.F .sm) (Ψ' := p1ollUni (p1ggcPoly K.C.W hR)) (E' := K.C.W)
      (b := b) (b' := fun z => b (g z)) hdU hb hG (fun x hx => hx.2.2) hA
      (hb.comp hdU.isScSmoothOn_inv fun z hz => hdU.mapsTo_inv hz) hG
      (by rintro _ ⟨x, hx, rfl⟩; rw [hgl x hx]; exact hx.2.2) hB h₁ h₂
  refine ⟨U, _, τ, Θ, hqU, hqq, hl, fun x hx => hiso x (hUV hx), fun x _ => ?_,
    fun k hk f => ?_⟩
  · exact p1hsTb_fib (Ψ := p1g2Psi X.F .sm) (Ψ' := p1ollUni (p1ggcPoly K.C.W hR))
      (E' := K.C.W) _ τ x
  · have hk' := hHx _ hk _ (hiso _ (hUV hk))
    have e₁ : ∀ ζ : Form E2 sphere3, f.symm.φ.pullbackForm ζ = ζ := fun ζ =>
      NodalSurface.Iso.pullbackForm_of_eq_id (X := sphere3) f.symm.φ
        (p1sm_sphere3_iso_apply f.symm.φ) ζ
    have e₂ : ∀ ζ : Form E2 sphere3, f.φ.pullbackForm ζ = ζ := fun ζ =>
      NodalSurface.Iso.pullbackForm_of_eq_id (X := sphere3) f.φ (p1sm_sphere3_iso_apply f.φ) ζ
    refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · have h1 := (hk' ξ).1 _ ((p1hp_sm_rep_iff HX k ξ).1 hξ)
      exact (congrArg ((p1hsB K hR p1zfd).Rep (Θ k)) (e₁ ξ)).mpr h1
    · have h1 := (hk' ξ).2 _ hξ
      have e : Bo (b ((p1zbW X HX .sm).p k)).down.1 (p1olbCo (Θ k)) = k.1.2.2 := by
        have h := h₁ _ hk k.1.2.2
        rw [hgl _ hk] at h
        exact h
      rw [e] at h1
      exact (congrArg ((p1zbW X HX .sm).Rep k) (e₂ ξ)).mpr ((p1hp_sm_rep_iff HX k ξ).2 h1)

include S hX in
/-- **Every chart of a family of small size is comparable to every chart at a smooth map**, with
forms. -/
theorem p1hp_loc_all (i : P1GIdx X.nN X.nT X.nC) (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1zbW X HX i) (p1hsB K hR p1zfd) := by
  by_cases h : i = .sm
  · subst h; exact p1hp_loc_sm S hX HX K hR
  · exact p1hsB_loc_nodal S hX HX h K hR

end Loc

end GWMemoir
