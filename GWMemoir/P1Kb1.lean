import GWMemoir.P1Hs7
import GWMemoir.P1Hk6

/-!
# The change of the smooth centre on the `(0,1)`-forms with a family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Theorem 1.8
(pp. 14–15), Theorem 2.55 and Lemma 3.17, for the target `S²`.

Let `u, u' : S² → S²` be smooth, `R(a, y)` a smooth family of Möbius maps, and
`ex(u', η')(y) = R(a, y)(ex(u, η)(y))`.  A form `ζ` along `ex(u, η)` gives the form
`ζ'(y) = dR(a, y) ζ(y)` along `ex(u', η')`.  The readings `Γ(ex(u, η), u)⁻¹ ζ` and
`Γ(ex(u', η'), u')⁻¹ ζ'` correspond through the multiplication by a smooth function of the point,
of `a` and of `η`.  For `R = 1` this is `GWMemoir.p1hs_change`; for the base it is
`GWMemoir.p1hk6_change`.

* `p1kbN`: the multiplier in `ℝ³`; `p1kbN_incD`, `p1kbN_smooth`;
* **`p1kb_exists_coefs`**: the coefficients near `(a₀, η₀)`;
* **`p1kb_change`**: the fibre maps, sc-smooth on `[0]` and on `[1]`, depending on `a` and `η`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The multiplier in `ℝ³` -/

section Mult

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **`Γ(R e, a')⁻¹ dR Γ(e, a)`** in `ℝ³`, for a family `Φ(q, ·)` of maps of `S²`. -/
def p1kbN (Φ : P × S2 → S2) (q : P) (a a' e : S2) : E3 →L[ℝ] E3 :=
  (p1ollGi ((a' : E3), (Φ (q, e) : E3))).comp
    ((p1bvAmb Φ (q, (e : E3))).comp (p1ollGm ((a : E3), (e : E3))))

theorem p1kbN_incD {Φ : P × S2 → S2} {q : P} {a a' : S2} {v v' : E2}
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (q, w)) (ncM_localAddition.ex ⟨a, v⟩))
    (h : Φ (q, ncM_localAddition.ex ⟨a, v⟩) = ncM_localAddition.ex ⟨a', v'⟩) (w : E2) :
    p1kbN Φ q a a' (ncM_localAddition.ex ⟨a, v⟩) (incD a w) =
      incD a' (Ring.inverse (ncM_localAddition.transport jStd a' v')
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (q, w)) (ncM_localAddition.ex ⟨a, v⟩)
          (ncM_localAddition.transport jStd a v w))) := by
  change p1ollGi ((a' : E3), (Φ (q, ncM_ex ⟨a, v⟩) : E3))
    (p1bvAmb Φ (q, ((ncM_ex ⟨a, v⟩ : S2) : E3))
      (p1ollGm ((a : E3), ((ncM_ex ⟨a, v⟩ : S2) : E3)) (incD a w))) = _
  have h' : Φ (q, ncM_ex ⟨a, v⟩) = ncM_ex ⟨a', v'⟩ := h
  have h1 : ∀ z : E2, p1bvAmb Φ (q, ((ncM_ex ⟨a, v⟩ : S2) : E3)) (incD (ncM_ex ⟨a, v⟩) z) =
      incD (Φ (q, ncM_ex ⟨a, v⟩)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (q, w))
        (ncM_ex ⟨a, v⟩) z) := fun z => p1bvAmb_incD (w := (ncM_ex ⟨a, v⟩ : S2)) hd z
  rw [← p1oll_Gm_incD]
  refine (congrArg _ (h1 _)).trans ?_
  rw [h']
  exact (p1oll_Gi_incD _ _ _).symm

/-- The multiplier depends only on the map `Φ(q, ·)`. -/
lemma p1kbN_congr {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {Φ : P × S2 → S2}
    {Φ' : P' × S2 → S2} {q : P} {q' : P'} (h : ∀ w, Φ (q, w) = Φ' (q', w)) (a a' e : S2) :
    p1kbN Φ q a a' e = p1kbN Φ' q' a a' e := by
  have h1 : p1bvAmb Φ (q, (e : E3)) = p1bvAmb Φ' (q', (e : E3)) := by
    unfold p1bvAmb
    exact congrArg (fun f : E3 → E3 => fderiv ℝ f (e : E3)) (funext fun v => by rw [h])
  rw [p1kbN, p1kbN, h1, h]

theorem p1kbN_smooth {Φ : P × S2 → S2} {a a' e : P → S2} {q : P}
    (hΦ : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ (q, e q))
    (ha : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) ∞ a q)
    (ha' : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) ∞ a' q)
    (he : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) ∞ e q) (h : Φ (q, e q) ∈ ncM_hemi (a' q)) :
    ContDiffAt ℝ ∞ (fun q => p1kbN Φ q (a q) (a' q) (e q)) q := by
  have hc : ∀ {f : P → S2}, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) ∞ f q →
      ContDiffAt ℝ ∞ (fun q => ((f q : S2) : E3)) q := fun hf =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (n := 2) (m := ∞)).contMDiffAt.comp q hf)
  have hT : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) ∞ (fun q => Φ (q, e q)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := Φ) (f := fun q => (q, e q)) q hΦ
      (contMDiffAt_id.prodMk he)
  have h1 : ContDiffAt ℝ ∞ (fun q => p1ollGi ((a' q : E3), (Φ (q, e q) : E3))) q :=
    ContDiffAt.comp (g := p1ollGi) q (p1oll_Gi_smooth (r := ((a' q : E3), (Φ (q, e q) : E3))) h)
      ((hc ha').prodMk (hc hT))
  have h2 : ContDiffAt ℝ ∞ (fun q => p1bvAmb Φ (q, (e q : E3))) q :=
    ContDiffAt.comp (g := p1bvAmb Φ) q (p1bvAmb_smooth hΦ) (contDiffAt_id.prodMk (hc he))
  exact h1.clm_comp (h2.clm_comp (p1oll_Gm_smooth.contDiffAt.comp q ((hc ha).prodMk (hc he))))

end Mult

/-! ## 2. The coefficients -/

section Coef

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
  {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u}

/-- The family `(q, w) ↦ R(dec λ, y)(w)`, `q = (p, λ, c)`, `y` the point of `p` in the disc. -/
def p1kbF (dec : (Fin d → ℝ) →L[ℝ] V) (R : V → S2 → p1Conf3) (z : S2) (ε : ℝ)
    (r : P1BvArg d × S2) : S2 :=
  p1Mob (R (dec r.1.2.1) (p1ollY z ε r.1)) r.2

lemma p1kbF_smooth {dec : (Fin d → ℝ) →L[ℝ] V} {R : V → S2 → p1Conf3} {Λ : Set V}
    (hR : P1hkTw R Λ) {z : S2} {ε : ℝ} {q : P1BvArg d} (hq : dec q.2.1 ∈ Λ) (w : S2) :
    ContMDiffAt (𝓘(ℝ, P1BvArg d).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1kbF dec R z ε) (q, w) := by
  have h1 : ContMDiffAt 𝓘(ℝ, P1BvArg d) (𝓘(ℝ, V).prod 𝓘(ℝ, E2)) ∞
      (fun q : P1BvArg d => (dec q.2.1, p1ollY z ε q)) q :=
    (dec.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffAt.prodMk
      (p1ollY_smooth z ε q)
  have h2 : ContMDiffAt 𝓘(ℝ, P1BvArg d) p1I3 ∞
      (fun q : P1BvArg d => R (dec q.2.1) (p1ollY z ε q)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, V).prod 𝓘(ℝ, E2)) (g := fun q : V × S2 => R q.1 q.2) q
      (hR.smooth _ hq _) h1
  have h3 : ContMDiffAt (𝓘(ℝ, P1BvArg d).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun r : P1BvArg d × S2 => R (dec r.1.2.1) (p1ollY z ε r.1)) (q, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, P1BvArg d))
      (g := fun q : P1BvArg d => R (dec q.2.1) (p1ollY z ε q))
      (f := fun r : P1BvArg d × S2 => r.1) (q, w) h2 contMDiffAt_fst
  exact p1hd_mob_smoothAt h3 contMDiffAt_snd

include hu in
/-- **The coefficients of the change of the reading**, near a section `ξ₀` of `u*TS²` and
parameters `l₀` with `R(l₀, y)(ex(u, ξ₀)(y))` in the hemisphere of `u'(y)`. -/
theorem p1kb_exists_coefs (hA : DiscsInCharts A) {u' : S2 → S2}
    (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u') {dec : (Fin d → ℝ) →L[ℝ] V} {R : V → S2 → p1Conf3}
    {Λ : Set V} (hR : P1hkTw R Λ) {ξ₀ : Section E2 sphere3} (hξ₀ : IsContSection u ξ₀)
    {l₀ : Fin d → ℝ} (hl₀ : l₀ ≠ 0) (hlΛ : dec l₀ ∈ Λ)
    (hh : ∀ y : S2, p1Mob (R (dec l₀) y) (ncM_localAddition.ex ⟨u y, ξ₀ y⟩) ∈ ncM_hemi (u' y)) :
    ∃ (k : P1hsCoef A d (Module.finrank ℝ E3) (Module.finrank ℝ E3)) (ε : ℝ), 0 < ε ∧
      ∀ (l : Fin d → ℝ) (ξ : Section E2 sphere3), ‖l - l₀‖ < ε →
        (∀ i, ∀ p ∈ closedDisc, ‖p1hsRd A ξ i p - p1hsRd A ξ₀ i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc, ∀ a b, k.g i a b (p1bvCoord p l (p1hsRd A ξ i p)) =
          crd a (p1kbN (fun r : V × S2 =>
              p1Mob (R r.1 (p1bt9y (A.center i) (A.ε i) p)) r.2) (dec l)
            (u (p1bt9y (A.center i) (A.ε i) p)) (u' (p1bt9y (A.center i) (A.ε i) p))
            (ncM_localAddition.ex ⟨u (p1bt9y (A.center i) (A.ε i) p),
              ξ (p1bt9y (A.center i) (A.ε i) p)⟩) (Module.finBasis ℝ E3 b)) := by
  have ha : ∀ {f : S2 → S2}, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f → ∀ (z : S2) (ε : ℝ)
      (q : P1BvArg d), ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (fun q => f (p1ollY z ε q)) q :=
    fun hf z ε q => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (hf _) (p1ollY_smooth z ε q)
  let T : ∀ i : Fin A.nd, P1BvArg d → S2 := fun i q =>
    p1kbF dec R (A.center i) (A.ε i) (q, p1hsE u (A.center i) (A.ε i) q)
  let Ω₀ : Fin A.nd → Set (P1BvArg d) := fun i => p1hsEO u d (A.center i) (A.ε i) ∩
    {q | dec q.2.1 ∈ Λ}
  have hΩ₀ : ∀ i, IsOpen (Ω₀ i) := fun i => (p1hsEO_isOpen hu _ _).inter
    (hR.isOpen.preimage (dec.continuous.comp (continuous_fst.comp continuous_snd)))
  have hTc : ∀ i, ContinuousOn (T i) (Ω₀ i) := fun i q hq => by
    have h : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (T i) q :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P1BvArg d).prod 𝓘(ℝ, E2))
        (g := p1kbF dec R (A.center i) (A.ε i))
        (f := fun q => (q, p1hsE u (A.center i) (A.ε i) q)) q (p1kbF_smooth hR hq.2 _)
        (contMDiffAt_id.prodMk (p1hsE_smooth hu hq.1))
    exact h.continuousAt.continuousWithinAt
  let Ω : Fin A.nd → Set (P1BvArg d) := fun i => Ω₀ i ∩
    {q | T i q ∈ ncM_hemi (u' (p1ollY (A.center i) (A.ε i) q))}
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => by
    have h1 : Continuous fun q : P1BvArg d => u' (p1ollY (A.center i) (A.ε i) q) :=
      continuous_iff_continuousAt.2 fun q => (ha hu' _ _ q).continuousAt
    have h3 : ContinuousOn (fun q : P1BvArg d =>
        (inner ℝ (u' (p1ollY (A.center i) (A.ε i) q) : E3) (T i q : E3) : ℝ)) (Ω₀ i) :=
      (continuous_subtype_val.comp h1).continuousOn.inner
        (continuous_subtype_val.comp_continuousOn (hTc i))
    exact h3.isOpen_inter_preimage (hΩ₀ i) (isOpen_Ioi (a := (0 : ℝ)))
  have hK : ∀ i, ∀ p ∈ closedDisc, (p, l₀, p1hsRd A ξ₀ i p) ∈ Ω i := fun i p hp => by
    refine ⟨⟨S2DegLin.place_mem_s2UDom hA i (closedDisc_sub_KP hp), hlΛ⟩, ?_⟩
    have h := hh (p1bt9y (A.center i) (A.ε i) p)
    have e := p1hsE_pt hA ξ₀ l₀ i hp
    change p1Mob (R (dec l₀) (p1bt9y (A.center i) (A.ε i) p))
      (p1hsE u (A.center i) (A.ε i) (p, l₀, p1hsRd A ξ₀ i p)) ∈
        ncM_hemi (u' (p1bt9y (A.center i) (A.ε i) p))
    rw [e]; exact h
  obtain ⟨k, e, he, H⟩ := p1hs_exists_coef hu hA hξ₀ hl₀ (f := fun i q =>
      p1kbN (p1kbF dec R (A.center i) (A.ε i)) q (u (p1ollY (A.center i) (A.ε i) q))
        (u' (p1ollY (A.center i) (A.ε i) q)) (p1hsE u (A.center i) (A.ε i) q)) hΩ
    (fun i q hq => (p1kbN_smooth (p1kbF_smooth hR hq.1.2 _) (ha hu _ _ q) (ha hu' _ _ q)
      (p1hsE_smooth hu hq.1.1) hq.2).contDiffWithinAt) hK
  refine ⟨k, e, he, fun l ξ hl hξ i p hp a b => ?_⟩
  have e₁ := (H i p hp l _ hl (hξ i p hp)).2 a b
  rw [p1hsE_pt hA ξ l i hp] at e₁
  refine e₁.trans (congrArg (fun T : E3 →L[ℝ] E3 => crd a (T (Module.finBasis ℝ E3 b))) ?_)
  exact p1kbN_congr (fun w => rfl) _ _ _

end Coef

/-! ## 3. The fibre maps -/

section Change

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
variable (C C' : P1ggCentre)

/-- **The form `dR ζ` along `R · w`.** -/
def p1kbPush (c : S2 → p1Conf3) (w : S2 → S2) (ζ : Form E2 sphere3) : Form E2 sphere3 := fun y =>
  (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (w y)).comp (ζ y)

/-- **The change of the centre as fibre maps with a family of Möbius maps**, near `v₀`: `S` gives
the blocks of sections `η_v` of `u*TS²`, `ℓ` the parameters of the family, and
`R(ℓ(v₀), y)(ex(u, η_{v₀})(y))` lies in the hemisphere of `u'(y)`. -/
theorem p1kb_change {R : Pa → S2 → p1Conf3} {Λ : Set Pa} (hR : P1hkTw R Λ)
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) {v₀ : (parDom V W) 0} (hv₀ : v₀ ∈ G)
    {S : (parDom V W) 0 → C.W 0} (hS : IsScSmooth (E := parDom V W) (F := C.W) G S)
    {ℓ : (parDom V W) 0 → (ScBanach.const Pa) 0}
    (hℓ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G ℓ) (hℓ₀ : ℓ v₀ ∈ Λ)
    (hh : ∀ y : S2, p1Mob (R (ℓ v₀) y) (p1hsU C (S v₀) y) ∈ ncM_hemi (C'.u y)) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ v₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ T : (parDom V W) 0 → (p1olbFb C) 0 →L[ℝ] (p1olbFb C') 0, P1BvFib G' T ∧
      ∀ v ∈ G', ∀ η η' : Section E2 sphere3, IsContSection C.u η → IsRep η (S v).1 →
        (∀ y : S2, p1Mob (R (ℓ v) y) (ncM_localAddition.ex ⟨C.u y, η y⟩) =
          ncM_localAddition.ex ⟨C'.u y, η' y⟩) →
        ∀ ζ : Form E2 sphere3, IsAntiOff jStd sphere3 C'.u (p1ollRd C'.u η' (p1kbPush (R (ℓ v))
            (fun y => ncM_localAddition.ex ⟨C.u y, η y⟩) ζ)) →
          ∀ w : (p1olbFb C) 0, IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
              (p1ollRd C.u η ζ) w.1 →
            IsFormRep (A := C'.A) (δ := C'.δ) (h0 := C'.h0) (hmono := C'.hmono)
              (p1ollRd C'.u η' (p1kbPush (R (ℓ v))
                (fun y => ncM_localAddition.ex ⟨C.u y, η y⟩) ζ)) (T v w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto C.A rfl
  obtain ⟨As, hAs⟩ := exists_sectionAtlas_discsInCharts (E := E2) sphere3 ncMU
    contMDiff_ncMU.continuous rfl
  let ξ₀ := p1g20Sec C (S v₀)
  obtain ⟨hc₀, hr₀⟩ := p1g20Sec_spec C (S v₀)
  -- coordinates of the parameters, with one more coordinate equal to `1`
  let m := Module.finrank ℝ (Pa × ℝ)
  let b : (Pa × ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    (Module.finBasis ℝ (Pa × ℝ)).equivFun.toContinuousLinearEquiv
  let dec : (Fin m → ℝ) →L[ℝ] Pa := (ContinuousLinearMap.fst ℝ Pa ℝ).comp (b.symm : _ →L[ℝ] Pa × ℝ)
  let enc : Pa → (Fin m → ℝ) := fun a => b (a, 1)
  have hde : ∀ a, dec (enc a) = a := fun a => by
    change (b.symm (b (a, 1))).1 = a
    rw [b.symm_apply_apply]
  have henc : ContDiff ℝ ∞ enc := b.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hen0 : ∀ a, enc a ≠ 0 := fun a h => by
    have h1 : ((a, 1) : Pa × ℝ) = 0 := b.injective (h.trans (map_zero b).symm)
    exact one_ne_zero (congrArg Prod.snd h1)
  let l : (parDom V W) 0 → (Fin m → ℝ) := fun v => enc (ℓ v)
  have hdl : ∀ v, dec (l v) = ℓ v := fun v => hde _
  obtain ⟨k, ε, hε, hcoef⟩ := p1kb_exists_coefs C.hu C.hA C'.hu (dec := dec) hR hc₀ (hen0 (ℓ v₀))
    (by rw [hde]; exact hℓ₀) (by intro y; rw [hde]; exact hh y)
  have hF : FormsDense jStd C.A C.δ C.h0 C.hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu jStd C.A C.hA C.δ C.h0 C.hmono
  have hF' : FormsDense jStd C'.A C'.δ C'.h0 C'.hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto C'.hu jStd C'.A C'.hA C'.δ C'.h0 C'.hmono
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto C'.hu jStd
    C'.A C'.hA C'.δ C'.h0 C'.hmono hF'
  obtain ⟨I, hI⟩ := p1oll_inc_op C.hu C.A C.hA C.δ C.h0 C.hmono As C.δ C.h0 C.hmono
  obtain ⟨I₂, hI₂⟩ := p1bv_exists_transfer (p1nsCst E3 As) C.δ C.h0 C.hmono (p1nsCst E3 C.A)
    C.δ C.h0 C.hmono
  obtain ⟨R₂, hR₂⟩ := p1bv_exists_transfer (p1nsCst E3 C.A) C.δ C.h0 C.hmono (p1nsCst E3 As)
    C.δ C.h0 C.hmono
  obtain ⟨Ro, hRo⟩ := p1oll_ret_op C'.hu C'.A C'.hA C'.δ C'.h0 C'.hmono As C.δ C.h0 C.hmono
  -- the neighbourhood
  have hdG₀ : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have hls : IsScSmooth (E := parDom V W) (F := ScBanach.const (Fin m → ℝ)) G l :=
    p1cc_sm_comp henc hG hℓ
  have hSc : ContinuousOn S G := hS.isSc1.isSc0.continuousOn_base
  have hlc : ContinuousOn l G := hls.isSc1.isSc0.continuousOn_base
  have hSc' : ContinuousOn (fun v => (S v).1) G := continuous_subtype_val.comp_continuousOn hSc
  have hlc' : ContinuousOn (fun v => ‖l v - l v₀‖) G := (hlc.sub continuousOn_const).norm
  set G' : Set ((parDom V W) 0) :=
    (G ∩ (fun v => (S v).1) ⁻¹' {w | ‖w - (S v₀).1‖ * (S2DegLin.s2SupK C.hu C.A C.hA + 1) < ε}) ∩
      (G ∩ (fun v => ‖l v - l v₀‖) ⁻¹' Iio ε) with hG'
  have hG'o : IsOpen G' := (hSc'.isOpen_inter_preimage hG
    (isOpen_lt ((continuous_id.sub continuous_const).norm.mul continuous_const)
      continuous_const)).inter (hlc'.isOpen_inter_preimage hG isOpen_Iio)
  have hv₀' : v₀ ∈ G' := ⟨⟨hv₀, by
    change ‖(S v₀).1 - (S v₀).1‖ * _ < ε
    rw [sub_self, norm_zero, zero_mul]; exact hε⟩, hv₀, by
    change ‖l v₀ - l v₀‖ < ε
    rw [sub_self, norm_zero]; exact hε⟩
  have hG'G : G' ⊆ G := fun v hv => hv.1.1
  have hdG : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hS' : IsScSmooth (E := parDom V W) (F := blocks C.A C.δ C.h0 C.hmono) G'
      fun v => (S v).1 :=
    (p1ncbIncl _).isScSmooth (isScDomain_univ _) |>.comp hdG (isScDomain_univ _)
      (hS.of_subset hdG hG'G) (mapsTo_univ _ _)
  have hm : IsScSmooth (E := parDom V W) (F := p1hsCX C.A m C.δ C.h0 C.hmono) G'
      fun v => (l v, (S v).1) := (hls.of_subset hdG hG'G).scPair hdG hS'
  refine ⟨G', hG'o, hv₀', hG'G,
    fun v => (P 0).comp ((Ro 0).comp ((R₂ 0).comp
      ((p1hsC_clm k C.hu C.hA GS C.δ C.h0 C.hmono
        ((l v, (S v).1) : (p1hsCX C.A m C.δ C.h0 C.hmono) 0)).comp
        ((I₂ 0).comp ((I 0).comp (p1ncbIncl hF 0)))))), ?_, ?_⟩
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o (P1BvFib.op hG'o Ro)
      (P1BvFib.comp hG'o (P1BvFib.op hG'o R₂) (P1BvFib.comp hG'o (p1hsFib_coef hG'o hm)
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I₂)
          (P1BvFib.comp hG'o (P1BvFib.op hG'o I) (P1BvFib.op hG'o (p1ncbIncl hF)))))))
  intro v hv η η' hcη hrη he ζ hanti w hw
  have hcf := hcoef (l v) η hv.2.2
    fun i p hp => p1hs_near hcη hc₀ hrη hr₀ hv.1.2 i hp
  rw [hdl v] at hcf
  have f1 := hI₂ _ _ (hI _ _ hw)
  have f2 := p1hs_coef_rep (hu := C.hu) (hA := C.hA) (G := GS) hrη (l v)
    (L := fun y : S2 => p1kbN (fun r : Pa × S2 => p1Mob (R r.1 y) r.2) (ℓ v) (C.u y) (C'.u y)
      (ncM_localAddition.ex ⟨C.u y, η y⟩)) hcf f1
  have f3 := hRo _ _ (hR₂ _ _ f2)
  have e : p1bvMl (fun y => retrD (C'.u y)) (p1bvMl (fun y : S2 =>
      p1kbN (fun r : Pa × S2 => p1Mob (R r.1 y) r.2) (ℓ v) (C.u y) (C'.u y)
        (ncM_localAddition.ex ⟨C.u y, η y⟩))
        (p1bvMl (fun y => incD (C.u y)) (p1ollRd C.u η ζ))) = p1ollRd C'.u η' (p1kbPush (R (ℓ v))
          (fun y => ncM_localAddition.ex ⟨C.u y, η y⟩) ζ) := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
    change retrD (C'.u y) (p1kbN (fun r : Pa × S2 => p1Mob (R r.1 y) r.2) (ℓ v) (C.u y) (C'.u y)
      (ncM_localAddition.ex ⟨C.u y, η y⟩)
      (incD (C.u y) (Ring.inverse (ncM_localAddition.transport jStd (C.u y) (η y)) (ζ y x)))) =
        Ring.inverse (ncM_localAddition.transport jStd (C'.u y) (η' y))
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (R (ℓ v) y))
            (ncM_localAddition.ex ⟨C.u y, η y⟩) (ζ y x))
    rw [p1kbN_incD (Φ := fun r : Pa × S2 => p1Mob (R r.1 y) r.2)
      ((contMDiff_p1Mob_left (R (ℓ v) y)).mdifferentiableAt (by simp)) (he y), retrD_incD,
      p1oll_tr_inv]
  replace f3 := (congrArg (fun r => IsFormRep (A := C'.A) (δ := C'.δ) (h0 := C'.h0)
    (hmono := C'.hmono) r _) e).mp f3
  have hmem := formsSub_le jStd C'.A C'.δ C'.h0 C'.hmono ⟨_, hanti, f3⟩
  exact (congrArg (fun r => IsFormRep (A := C'.A) (δ := C'.δ) (h0 := C'.h0) (hmono := C'.hmono)
    (p1ollRd C'.u η' _) r) (congrArg Subtype.val (hP _ hmem))).mpr f3

end Change

end GWMemoir
