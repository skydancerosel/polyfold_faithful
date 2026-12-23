import GWMemoir.P1Kw1
import GWMemoir.P1Ke4

/-!
# The memoir's bundle charts of `W` at the smooth maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Definition 3.9
and §4.3, for `S²` in the class `[S²]`.

Let `L` be a local addition of `S²` and `Γ` a smooth complex linear trivialisation along its fibres
(`GWMemoir.P1kwTr`).  Over the chart `η ↦ L.ex(u, η)` of Definition 3.9 at a smooth map `u` the memoir
takes the trivial bundle with fibre the `(0,1)`-forms along `u`, in which `ξ` over `η` is the form
`Γ(ex(u, η), ξ)` along `ex(u, η)`.

* `p1kw_loc_of_emb`, `p1kw_good_of_emb`: bundle charts over an open embedding of the base;
* `p1kwForm`, `P1kwMod`: the form `Γ(ex(u, η), ξ)`, and "`w` represents `ζ`";
* `p1kwSB`: the bundle chart; `p1kwS_maps`, `P1kwSm`: the change of the vectors, inverse maps which
  are sc-smooth on `[0]` and on `[1]`; `P1kwSm.loc`: the comparison with `GWMemoir.p1hsB`;
* `p1kwSBd`: the bundle data, with the section `∂̄`; **`P1kwChartS`**: the memoir's bundle chart at
  a smooth map; `p1kwS_exists`: it exists for all small radii;
* **`p1kwS_loc`**: it is comparable, with forms, with a chart of the family `GWMemoir.p1keBd`, for all
  small radii, and its section represents `∂̄`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory Bundle
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. A bundle chart over an open embedding of the base -/

section Emb

variable {d : ℝ} {A B : P1zbB d}

/-- **Two bundle charts over an sc-diffeomorphism onto an open subset**: when every object of `A` is
an object of `B`, through a map `τ`, the comparison at the pairs `(q, τ q)` gives the comparison. -/
theorem p1kw_loc_of_emb (hB : B.Good) {τ : A.O → B.O} (hi : ∀ q, Nonempty ((A.ob q).Iso (B.ob (τ q))))
    (h : ∀ q, P1zbLocAt A B q (τ q)) : P1zbLoc A B := fun q q' ⟨f⟩ => by
  obtain ⟨g⟩ := hi q
  obtain rfl : τ q = q' := hB.inj _ _ ⟨g.symm.trans f⟩
  exact h q

/-- **The conditions on `A`** follow from those on `B`. -/
theorem p1kw_good_of_emb (hB : B.Good) {τ : A.O → B.O} (hτ : Injective τ)
    (hob : ∀ q, A.ob q = B.ob (τ q)) (h : ∀ q, P1zbLocAt A B q (τ q)) : A.Good where
  ex k := by
    obtain ⟨V, V', σ, Θ, hq, -, hl, hi, -, hr⟩ := h (A.p k)
    obtain ⟨f⟩ : Nonempty ((A.ob (A.p k)).Iso (B.ob (B.p (Θ k)))) := by
      rw [hl.covers k hq]; exact hi _ hq
    obtain ⟨ξ, hξ⟩ := hB.ex (Θ k)
    exact ⟨_, (hr k hq f).2 ξ hξ⟩
  uniq k k' hk f ξ h1 h2 := by
    obtain ⟨V, V', σ, Θ, hq, -, hl, hi, -, hr⟩ := h (A.p k)
    have hq' : A.p k' ∈ V := hk ▸ hq
    obtain ⟨g⟩ : Nonempty ((A.ob (A.p k)).Iso (B.ob (B.p (Θ k)))) := by
      rw [hl.covers k hq]; exact hi _ hq
    obtain ⟨g'⟩ : Nonempty ((A.ob (A.p k')).Iso (B.ob (B.p (Θ k')))) := by
      rw [hl.covers k' hq']; exact hi _ hq'
    have e1 := (hr k hq g).1 ξ h1
    have e2 := (hr k' hq' g').1 _ h2
    have hp : B.p (Θ k) = B.p (Θ k') := by rw [hl.covers k hq, hl.covers k' hq', hk]
    have e3 : Θ k = Θ k' := by
      refine hB.uniq _ _ hp (g.symm.trans (f.trans g')) _ e1 ?_
      have e : (g.symm.trans (f.trans g')).symm.φ.pullbackForm (g.symm.φ.pullbackForm ξ) =
          g'.symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) := by
        rw [← p1zb_pull_via g (f.trans g') ξ, ← NodalSurface.Iso.pullbackForm_trans]
        exact p1zb_pull_congr _ _ (fun y => rfl) ξ
      rwa [e]
    obtain ⟨Ψ, hΨ⟩ := hl.zero
    have h3 := hΨ.left_inv k hq
    rw [e3, hΨ.left_inv k' hq'] at h3
    exact h3.symm
  rigid x := by rw [hob]; exact hB.rigid _
  inj x y hi := hτ (hB.inj _ _ (by rwa [← hob, ← hob]))

end Emb

/-! ## 2. The bundle over a chart at a smooth map -/

section Sm

variable {L : LocalAddition E2 S2} (T : P1kwTr L)

/-- **The form `Γ(ex(u, η), ξ)`** along `ex(u, η)`, for a form `ξ` along `u`:
`y ↦ Γ(u(y), η(y)) ∘ ξ(y)`. -/
def p1kwForm (u : S2 → S2) (η : Section E2 sphere3) (ξ : Form E2 sphere3) : Form E2 sphere3 :=
  p1bvMl (fun y : S2 => T.Γ (u y) (η y)) ξ

/-- **`w` represents the form `ζ` along `α` over `z`**, for the trivialisation `Γ`: up to the
identification of the domain with `S²` the map is `ex(u, η)` and `ζ = Γ(ex(u, η), ξ)`, with `η`, `ξ`
given by the blocks `z`, `w`. -/
def P1kwMod (C : P1ggCentre) {d : ℝ} (z : C.W 0) (w : (p1olbFb C) 0) (α : StableMap omS2 3 3 d)
    (ζ : Form E2 α.dom) : Prop :=
  ∃ (φ : α.dom.Iso sphere3) (ξ : Form E2 sphere3),
    (∀ y : S2, L.ex ⟨C.u y, p1g20Sec C z y⟩ = α.u (φ.symm.φ y)) ∧
    IsAntiOff jStd sphere3 C.u ξ ∧
    IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 ∧
    (φ.symm.pullbackForm ζ : Form E2 sphere3) = p1kwForm T C.u (p1g20Sec C z) ξ

variable {T} in
lemma p1kwForm_anti {u : S2 → S2} {η : Section E2 sphere3} {ξ : Form E2 sphere3}
    (h : ∀ y, (y, incD (u y) (η y)) ∈ (T.D.preimage fun p : S2 × E3 => (u p.1, p.2)))
    (hξ : IsAntiOff jStd sphere3 u ξ) (y : S2) :
    p1kwForm T u η ξ y ∈ sphere3.antiLinearForms jStd (L.ex ⟨u y, η y⟩) y := by
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have h1 : jStd.J (u y) (ξ y v) = -(ξ y (jStdMap y v)) :=
    (NodalSurface.mem_antiLinearForms _ _).1 (hξ y fun q hq => hq.elim) v
  have h3 : (⟨u y, η y⟩ : TangentBundle 𝐈 S2) ∈ T.O := by
    have h4 := (h y).1.1
    change p1kwPt (u y) (incD (u y) (η y)) ∈ T.O at h4
    rwa [p1kwPt_incD] at h4
  have h2 := fun x : E2 => congrArg (fun S : E2 →L[ℝ] E2 => S x) (T.comp_J _ _ h3)
  change jStd.J _ (T.Γ (u y) (η y) (ξ y v)) = -(T.Γ (u y) (η y) (ξ y (jStdMap y v)))
  have h5 := h2 (ξ y v)
  change T.Γ (u y) (η y) (jStd.J (u y) (ξ y v)) = _ at h5
  refine h5.symm.trans ?_
  rw [h1, map_neg]

/-- An isomorphism of `S²` with its marked points is the identity. -/
lemma p1kw_iso_id {d : ℝ} {α : StableMap omS2 3 3 d} (φ ψ : α.dom.Iso sphere3) (ζ : Form E2 α.dom) :
    (φ.symm.pullbackForm ζ : Form E2 sphere3) = ψ.symm.pullbackForm ζ := by
  have h : φ.symm.φ = ψ.symm.φ := Diffeomorph.ext fun y => p1ol_iso_sub φ ψ y
  funext y
  change (ζ (φ.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm.φ y) =
    (ζ (ψ.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ.symm.φ y)
  rw [h]

variable (K : P1hsCen) {r R d : ℝ}

/-- **The memoir's bundle chart over a chart at a smooth map**: the trivial bundle with fibre the
`(0,1)`-forms along `u`; the vector `ξ` over `η` represents the form `Γ(ex(u, η), ξ)` along the
object `o(η)`. -/
def p1kwSB (hr : 0 < r) (ob : p1ggcO K.C.W r → StableMap omS2 3 3 d) : P1zbB d where
  O := p1ggcO K.C.W r
  P := p1ggcPoly K.C.W hr
  ob := ob
  K := p1olbK K.C.W (p1olbFb K.C) r
  p := p1olbP K.C.W (p1olbFb K.C) r
  B := p1olbBun K.C hr
  Rep k ζ := P1kwMod T K.C (p1olbP K.C.W (p1olbFb K.C) r k).down.1 (p1olbCo k)
    (ob (p1olbP K.C.W (p1olbFb K.C) r k)) ζ

/-- **The fibre maps between the two trivialisations**: for small `η` there are maps of the forms
along `u`, sc-smooth on `[0]` and on `[1]`, which carry the vector of a form for `Γ` to its vector for
the transport of `ncM_localAddition`, and back. -/
theorem p1kwS_maps : ∃ ε > 0, ∃ A A' : (parDom ℝ K.C.W) 0 → (p1olbFb K.C) 0 →L[ℝ] (p1olbFb K.C) 0,
    P1BvFib {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε} A ∧
    P1BvFib {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε} A' ∧
    (∀ (z : K.C.W 0), ‖z‖ < ε → ∀ y : S2, IsUnit (T.Γ (K.C.u y) (p1g20Sec K.C z y))) ∧
    ∀ (R d : ℝ) (z : K.C.W 0) (x' : p1ggcO K.C.W R), ‖z‖ < ε →
      (∀ y, p1hsU K.C x'.down.1 y = L.ex ⟨K.C.u y, p1g20Sec K.C z y⟩) →
      ∀ (w : (p1olbFb K.C) 0) (ζ : Form E2 (p1hsMap K R d x').dom),
        (P1kwMod T K.C z w (p1hsMap K R d x') ζ →
          P1ollMod K.C x'.down.1 (A ((0 : ℝ), z) w) (p1hsMap K R d x') ζ) ∧
        (P1ollMod K.C x'.down.1 w (p1hsMap K R d x') ζ →
          P1kwMod T K.C z (A' ((0 : ℝ), z) w) (p1hsMap K R d x') ζ) := by
  have huc' : ∀ {f : S2 → S2}, ContMDiff 𝐈 𝐈 ∞ f → ContMDiff (𝐈.prod 𝓘(ℝ, E3))
      (𝐈.prod 𝓘(ℝ, E3)) ∞ (fun p : S2 × E3 => (f p.1, p.2)) := fun hf =>
    (hf.comp contMDiff_fst).prodMk contMDiff_snd
  have huc := huc' K.C.hu
  set N : Set (S2 × E3) := T.D.preimage fun p : S2 × E3 => ((K.C.u : S2 → S2) p.1, p.2) with hN
  have hNo : IsOpen N := T.D_isOpen.preimage huc.continuous
  have hN0 : ∀ y : S2, (y, (0 : E3)) ∈ N := fun y => T.zero_mem_D _
  obtain ⟨ε₁, he₁, A, hA, H₁⟩ := p1kw_mul K.C (m := fun p => T.m ((K.C.u : S2 → S2) p.1, p.2)) hNo hN0
    (T.m_smooth.comp huc.contMDiffOn fun _ h => h)
  obtain ⟨ε₂, he₂, A', hA', H₂⟩ := p1kw_mul K.C (m := fun p => T.mi ((K.C.u : S2 → S2) p.1, p.2)) hNo
    hN0 (T.mi_smooth.comp huc.contMDiffOn fun _ h => h)
  have hGo : IsOpen {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < min ε₁ ε₂} :=
    isOpen_lt continuous_snd.norm continuous_const
  have hG₁ : {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < min ε₁ ε₂} ⊆
      {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε₁} := fun p (h : ‖p.2‖ < _) =>
    show ‖p.2‖ < ε₁ from h.trans_le (min_le_left _ _)
  have hG₂ : {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < min ε₁ ε₂} ⊆
      {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε₂} := fun p (h : ‖p.2‖ < _) =>
    show ‖p.2‖ < ε₂ from h.trans_le (min_le_right _ _)
  refine ⟨min ε₁ ε₂, lt_min he₁ he₂, A, A', hA.mono hGo hG₁, hA'.mono hGo hG₂, fun z hz y => ?_, fun R d z x' hz hx w ζ => ⟨?_, ?_⟩⟩
  · obtain ⟨hc, hr⟩ := p1g20Sec_spec K.C z
    exact P1kwTr.unit ((H₁ ((0 : ℝ), z) (hz.trans_le (min_le_left _ _)) _ hc hr).1 y)
  · rintro ⟨φ, ξ, he, ha, hw, hζ⟩
    obtain ⟨hc, hr⟩ := p1g20Sec_spec K.C z
    obtain ⟨η', hc', hr', he'⟩ := p1oll_rep_any (p1hs_rep (K := K) (d := d) x') φ
    obtain ⟨hD, H⟩ := H₁ ((0 : ℝ), z) (hz.trans_le (min_le_left _ _)) _ hc hr
    have hex : ∀ y : S2, ncM_localAddition.ex ⟨K.C.u y, η' y⟩ =
        L.ex ⟨K.C.u y, p1g20Sec K.C z y⟩ := fun y => (he' y).trans (he y).symm
    have hanti : ∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd ((p1hsMap K R d x').u (φ.symm.φ y)) y := fun y => by
      rw [hζ, ← he y]
      exact p1kwForm_anti hD ha y
    refine ⟨φ, η', hc', hr', he', hanti, ?_⟩
    have e : p1ollRd K.C.u η' (φ.symm.pullbackForm ζ) = p1bvMl (fun y : S2 =>
        (Ring.inverse (ncM_localAddition.transport jStd (K.C.u y) (η' y))).comp
          (T.Γ (K.C.u y) (p1g20Sec K.C z y))) ξ := by
      rw [hζ]; rfl
    rw [e]
    refine H _ (fun y x => T.m_incD (hD y) (hex y) x) ξ ?_ w hw
    rw [← e]
    exact p1ollRd_anti fun y => by rw [he' y]; exact hanti y
  · rintro ⟨φ, η', hc', hr', he', hanti, hw⟩
    obtain ⟨hc, hr⟩ := p1g20Sec_spec K.C z
    obtain ⟨hD, H⟩ := H₂ ((0 : ℝ), z) (hz.trans_le (min_le_right _ _)) _ hc hr
    have he : ∀ y : S2, L.ex ⟨K.C.u y, p1g20Sec K.C z y⟩ = (p1hsMap K R d x').u (φ.symm.φ y) :=
      fun y => by
        rw [← hx y, p1ol_iso_sub φ (NodalSurface.Iso.refl sphere3) y]
        rfl
    have hex : ∀ y : S2, ncM_localAddition.ex ⟨K.C.u y, η' y⟩ =
        L.ex ⟨K.C.u y, p1g20Sec K.C z y⟩ := fun y => (he' y).trans (he y).symm
    have hiv : ∀ (y : S2) (v : E2), T.Γ (K.C.u y) (p1g20Sec K.C z y)
        (Ring.inverse (T.Γ (K.C.u y) (p1g20Sec K.C z y)) v) = v := fun y v =>
      congrArg (fun S : E2 →L[ℝ] E2 => S v) (Ring.mul_inverse_cancel _ (P1kwTr.unit (hD y)))
    set ξ : Form E2 sphere3 := p1bvMl (fun y : S2 =>
        (Ring.inverse (T.Γ (K.C.u y) (p1g20Sec K.C z y))).comp
          (ncM_localAddition.transport jStd (K.C.u y) (η' y)))
        (p1ollRd K.C.u η' (φ.symm.pullbackForm ζ)) with hξ
    have hξ' : ∀ (y : S2) (x : E2), ξ y x = Ring.inverse (T.Γ (K.C.u y) (p1g20Sec K.C z y))
        ((φ.symm.pullbackForm ζ : Form E2 sphere3) y x) := fun y x =>
      congrArg (fun v : E2 => (Ring.inverse (T.Γ (K.C.u y) (p1g20Sec K.C z y)) : E2 →L[ℝ] E2) v)
        (p1oll_tr_inv _ _ _)
    have hζ : (φ.symm.pullbackForm ζ : Form E2 sphere3) = p1kwForm T K.C.u (p1g20Sec K.C z) ξ :=
      funext fun y => ContinuousLinearMap.ext fun x => by
        exact ((congrArg (fun v : E2 => T.Γ (K.C.u y) (p1g20Sec K.C z y) v) (hξ' y x)).trans
          (hiv y _)).symm
    have ha : IsAntiOff jStd sphere3 K.C.u ξ := fun y _ => by
      refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
      have h1 := (NodalSurface.mem_antiLinearForms _ _).1 (hanti y) v
      rw [← he y, hζ] at h1
      have h3 : (⟨K.C.u y, p1g20Sec K.C z y⟩ : TangentBundle 𝐈 S2) ∈ T.O := by
        have h4 := (hD y).1.1
        change p1kwPt (K.C.u y) (incD (K.C.u y) (p1g20Sec K.C z y)) ∈ T.O at h4
        rwa [p1kwPt_incD] at h4
      have h2 := congrArg (fun S : E2 →L[ℝ] E2 => S (ξ y v)) (T.comp_J _ _ h3)
      have h5 : T.Γ (K.C.u y) (p1g20Sec K.C z y) (jStd.J (K.C.u y) (ξ y v)) =
          T.Γ (K.C.u y) (p1g20Sec K.C z y) (-(ξ y (jStdMap y v))) :=
        (h2.trans h1).trans
          (map_neg (T.Γ (K.C.u y) (p1g20Sec K.C z y) : E2 →L[ℝ] E2) (ξ y (jStdMap y v) : E2)).symm
      have h6 := congrArg (fun v : E2 =>
        (Ring.inverse (T.Γ (K.C.u y) (p1g20Sec K.C z y)) : E2 →L[ℝ] E2) v) h5
      have h7 := fun v : E2 => congrArg (fun S : E2 →L[ℝ] E2 => S v)
        (Ring.inverse_mul_cancel _ (P1kwTr.unit (hD y)))
      exact ((h7 _).symm.trans h6).trans (h7 _)
    exact ⟨φ, ξ, he, ha, H _ (fun y x => T.mi_incD (hD y) (hex y) x) _ ha w hw, hζ⟩

/-- Every vector represents a form. -/
lemma p1kwMod_exists {z : K.C.W 0} {x' : p1ggcO K.C.W R}
    (hx : ∀ y, p1hsU K.C x'.down.1 y = L.ex ⟨K.C.u y, p1g20Sec K.C z y⟩) (w : (p1olbFb K.C) 0) :
    ∃ ζ, P1kwMod T K.C z w (p1hsMap K R d x') ζ := by
  obtain ⟨ξ, ha, hw⟩ := p1olb_exists_form K.C w
  let φ : (p1hsMap K R d x').dom.Iso sphere3 := NodalSurface.Iso.refl sphere3
  refine ⟨φ.pullbackForm (p1kwForm T K.C.u (p1g20Sec K.C z) ξ), φ, ξ, fun y => (hx y).symm, ha, hw, ?_⟩
  rw [← NodalSurface.Iso.pullbackForm_trans]
  exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => φ.φ.apply_symm_apply y) _

variable {T K} in
/-- The vector is determined by the form where `Γ` is invertible. -/
lemma P1kwMod.uniq {α : StableMap omS2 3 3 d} {z : K.C.W 0} {w w' : (p1olbFb K.C) 0}
    {ζ : Form E2 α.dom} (hu : ∀ y : S2, IsUnit (T.Γ (K.C.u y) (p1g20Sec K.C z y)))
    (h : P1kwMod T K.C z w α ζ) (h' : P1kwMod T K.C z w' α ζ) : w = w' := by
  obtain ⟨φ, ξ, -, -, hw, h2⟩ := h
  obtain ⟨φ', ξ', -, -, hw', h3⟩ := h'
  have h4 : p1kwForm T K.C.u (p1g20Sec K.C z) ξ = p1kwForm T K.C.u (p1g20Sec K.C z) ξ' := by
    rw [← h2, ← h3]; exact p1kw_iso_id φ φ' ζ
  have h5 : ξ = ξ' := funext fun y : S2 => ContinuousLinearMap.ext fun x => by
    have h6 := congrArg (fun S : E2 →L[ℝ] E2 => S x) (congrFun h4 y)
    change T.Γ (K.C.u y) (p1g20Sec K.C z y) (ξ y x) = T.Γ (K.C.u y) (p1g20Sec K.C z y) (ξ' y x) at h6
    have h7 := fun v : E2 => congrArg (fun S : E2 →L[ℝ] E2 => S v)
      (Ring.inverse_mul_cancel _ (hu y))
    exact ((h7 _).symm.trans (congrArg (fun v : E2 =>
      (Ring.inverse (T.Γ (K.C.u y) (p1g20Sec K.C z y)) : E2 →L[ℝ] E2) v) h6)).trans
      (h7 _)
  rw [← h5] at hw'
  exact Subtype.ext (hw.unique hw')

/-- **The fibre maps of the memoir's bundle chart over an sc-diffeomorphism `τ` onto an open subset**:
maps in both directions, inverse to each other, which are the change of the representing vectors. -/
structure P1kwSm {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (d : ℝ) (τ : p1ggcO K.C.W r → p1ggcO K.C.W R)
    (g : p1ggcO K.C.W R → p1ggcO K.C.W r) (ε : ℝ)
    (A A' : (parDom ℝ K.C.W) 0 → (p1olbFb K.C) 0 →L[ℝ] (p1olbFb K.C) 0) : Prop where
  diff : (p1ggcPoly K.C.W hr).IsScDiffeoOn (p1ggcPoly K.C.W hR) τ g univ (τ '' univ)
  fibA : P1BvFib {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε} A
  fibA' : P1BvFib {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε} A'
  small : ∀ x : p1ggcO K.C.W r, ‖x.down.1‖ < ε
  rep : ∀ (x : p1ggcO K.C.W r) (w : (p1olbFb K.C) 0) (ζ : Form E2 (p1hsMap K R d (τ x)).dom),
    P1kwMod T K.C x.down.1 w (p1hsMap K R d (τ x)) ζ →
      P1ollMod K.C (τ x).down.1 (A ((0 : ℝ), x.down.1) w) (p1hsMap K R d (τ x)) ζ
  rep' : ∀ (x : p1ggcO K.C.W r) (w : (p1olbFb K.C) 0) (ζ : Form E2 (p1hsMap K R d (τ x)).dom),
    P1ollMod K.C (τ x).down.1 w (p1hsMap K R d (τ x)) ζ →
      P1kwMod T K.C x.down.1 (A' ((0 : ℝ), x.down.1) w) (p1hsMap K R d (τ x)) ζ
  inv : ∀ (x : p1ggcO K.C.W r) (w : (p1olbFb K.C) 0),
    A' ((0 : ℝ), x.down.1) (A ((0 : ℝ), x.down.1) w) = w
  inv' : ∀ (x : p1ggcO K.C.W r) (w : (p1olbFb K.C) 0),
    A ((0 : ℝ), x.down.1) (A' ((0 : ℝ), x.down.1) w) = w

/-- **The fibre maps exist for small radii.** -/
theorem p1kwSm_exists : ∃ ε > 0, ∃ A A', ∀ (r R d : ℝ) (hr : 0 < r) (hR : 0 < R), r ≤ ε →
    ∀ (τ : p1ggcO K.C.W r → p1ggcO K.C.W R) (g : p1ggcO K.C.W R → p1ggcO K.C.W r),
      (∀ x y, p1hsU K.C (τ x).down.1 y = L.ex ⟨K.C.u y, p1g20Sec K.C x.down.1 y⟩) →
      (p1ggcPoly K.C.W hr).IsScDiffeoOn (p1ggcPoly K.C.W hR) τ g univ (τ '' univ) →
      P1kwSm T K hr hR d τ g ε A A' := by
  obtain ⟨ε, hε, A, A', hA, hA', hU, H⟩ := p1kwS_maps T K
  refine ⟨ε, hε, A, A', fun r R d hr hR hrε τ g hτ hd => ?_⟩
  have hb : ∀ x : p1ggcO K.C.W r, ‖x.down.1‖ < ε := fun x =>
    (mem_ball_zero_iff.1 x.down.2).trans_le hrε
  have hH := fun x : p1ggcO K.C.W r => H R d x.down.1 (τ x) (hb x) (hτ x)
  exact {
    diff := hd
    fibA := hA
    fibA' := hA'
    small := hb
    rep := fun x w ζ => (hH x w ζ).1
    rep' := fun x w ζ => (hH x w ζ).2
    inv := fun x w => by
      obtain ⟨ζ, hζ⟩ := p1kwMod_exists T K (d := d) (hτ x) w
      exact ((hH x _ ζ).2 ((hH x w ζ).1 hζ)).uniq (hU _ (hb x)) hζ
    inv' := fun x w => by
      obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (p1hs_rep (K := K) (d := d) (τ x)) w
      exact ((hH x _ ζ).1 ((hH x w ζ).2 hζ)).uniq hζ }

variable {T K} in
/-- **The local comparison** from the fibre maps. -/
theorem P1kwSm.loc {r R : ℝ} {hr : 0 < r} {hR : 0 < R} {τ : p1ggcO K.C.W r → p1ggcO K.C.W R}
    {g : p1ggcO K.C.W R → p1ggcO K.C.W r} {ε : ℝ}
    {A A' : (parDom ℝ K.C.W) 0 → (p1olbFb K.C) 0 →L[ℝ] (p1olbFb K.C) 0}
    (H : P1kwSm T K hr hR d τ g ε A A') (q : p1ggcO K.C.W r) :
    P1zbLocAt (p1kwSB T K hr fun x => p1hsMap K R d (τ x)) (p1hsB K hR d) q (τ q) := by
  have hG : IsOpen {p : (parDom ℝ K.C.W) 0 | ‖p.2‖ < ε} := isOpen_lt continuous_snd.norm
    continuous_const
  have hd := H.diff
  have h₁ : ∀ x ∈ (univ : Set (p1ggcO K.C.W r)), ∀ w,
      A' ((0 : ℝ), (g (τ x)).down.1) (A ((0 : ℝ), x.down.1) w) = w := fun x hx w => by
    rw [hd.left_inv x hx]; exact H.inv x w
  have h₂ : ∀ x ∈ (univ : Set (p1ggcO K.C.W r)), ∀ w,
      A ((0 : ℝ), x.down.1) (A' ((0 : ℝ), (g (τ x)).down.1) w) = w := fun x hx w => by
    rw [hd.left_inv x hx]; exact H.inv' x w
  have hbg : (p1ggcPoly K.C.W hR).IsScSmoothOn
      (saUPolyR (p1hs_univ_retract K.C.W) ⟨((0 : ℝ), (0 : K.C.W 0)), mem_univ _, mem_univ _⟩)
        (p1hsBm K.C.W r ∘ g) (τ '' univ) :=
    MPolyfold.IsScSmoothOn.comp (p1hsBm_smooth hr isOpen_univ) hd.isScSmoothOn_inv
      (fun _ _ => mem_univ _)
  let Θ : (p1kwSB T K hr fun x => p1hsMap K R d (τ x)).K → (p1hsB K hR d).K :=
    p1hsTb (Ψ := p1ollUni (p1ggcPoly K.C.W hr)) (Ψ' := p1ollUni (p1ggcPoly K.C.W hR))
      (E := K.C.W) (E' := K.C.W) (fun x => A (p1hsBm K.C.W r x).down.1) τ
  have hl : MBLocIso (p1olbBun K.C hr) (p1olbBun K.C hR) τ Θ univ (τ '' univ) :=
    p1hs_locIso_var (Ψ := p1ollUni (p1ggcPoly K.C.W hr))
      (Ψ' := p1ollUni (p1ggcPoly K.C.W hR)) (E := K.C.W) (E' := K.C.W)
      (b := p1hsBm K.C.W r) (b' := fun x' => p1hsBm K.C.W r (g x')) hd
      (p1hsBm_smooth hr isOpen_univ) hG (fun x _ => H.small x) H.fibA
      hbg hG
      (fun x' _ => H.small _) H.fibA' h₁ h₂
  refine ⟨univ, _, τ, Θ, mem_univ _, rfl, hl, fun x _ => ⟨StableMap.Iso.refl _⟩, fun x _ =>
    p1hsTb_fib (Ψ := p1ollUni (p1ggcPoly K.C.W hr))
      (Ψ' := p1ollUni (p1ggcPoly K.C.W hR)) (E := K.C.W) (E' := K.C.W) _ τ x, fun k _ f => ?_⟩
  have hp : ∀ (g : (p1hsMap K R d (τ (p1olbP K.C.W (p1olbFb K.C) r k))).Iso
      (p1hsMap K R d (τ (p1olbP K.C.W (p1olbFb K.C) r k)))) (ζ : Form E2 _),
      g.φ.pullbackForm ζ = ζ := fun g ζ => by
    rw [p1hs_haut K R d _ ⟨_, rfl⟩ g]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · exact (congrArg (P1ollMod K.C (τ (p1olbP K.C.W (p1olbFb K.C) r k)).down.1 _
      (p1hsMap K R d (τ (p1olbP K.C.W (p1olbFb K.C) r k)))) (hp f.symm ξ)).mpr (H.rep _ _ ξ hξ)
  · refine (congrArg (P1kwMod T K.C (p1olbP K.C.W (p1olbFb K.C) r k).down.1 (p1olbCo k)
      (p1hsMap K R d (τ (p1olbP K.C.W (p1olbFb K.C) r k)))) (hp f ξ)).mpr ?_
    have h := H.rep' _ _ ξ hξ
    have e := H.inv (p1olbP K.C.W (p1olbFb K.C) r k) (p1olbCo k)
    exact e ▸ h

variable {T K} in
/-- The vector of the memoir's bundle chart which represents `∂̄` exists. -/
theorem P1kwSm.dbar {r R : ℝ} {hr : 0 < r} {hR : 0 < R} {τ : p1ggcO K.C.W r → p1ggcO K.C.W R}
    {g : p1ggcO K.C.W R → p1ggcO K.C.W r} {ε : ℝ}
    {A A' : (parDom ℝ K.C.W) 0 → (p1olbFb K.C) 0 →L[ℝ] (p1olbFb K.C) 0}
    (H : P1kwSm T K hr hR d τ g ε A A') (x : p1ggcO K.C.W r) :
    P1kwMod T K.C x.down.1 (A' ((0 : ℝ), x.down.1) (p1hsK K hR (τ x).down.1))
      (p1hsMap K R d (τ x)) ((p1hsMap K R d (τ x)).dbar jStd) := H.rep' _ _ _
    (p1hs_mod_section K hR (p1hs_rep (τ x)))

end Sm

/-! ## 3. The bundle data over the charts of Definition 3.9 at a smooth map -/

section Data

variable {B : P1hiBase} {Q : P1hiExt B} {L : LocalAddition E2 S2} (T : P1kwTr L) (u : P1hsSm)
  {r R : ℝ} (hR : 0 < R) (hr : 0 < r)
  (τ : p1ggcO (p1hiCen u).C.W r → (p1hiFam (Q := Q) (.sm u R hR)).O) (hτ : Injective τ)

open scoped Classical in
/-- **The bundle data of the memoir over its chart at a smooth map**: the trivial bundle with fibre
the `(0,1)`-forms along `u`, in which `ξ` over `η` represents `Γ(ex(u, η), ξ)`; the section is the
vector which represents `∂̄`. -/
def p1kwSBd : P1hmBd (p1kjPull (p1hiFam (Q := Q) (.sm u R hR)) (p1ggcPoly (p1hiCen u).C.W hr) τ hτ) where
  F := cpFF (p1olbFb (p1hiCen u).C)
  D := cpData (p1kjPull (p1hiFam (Q := Q) (.sm u R hR)) (p1ggcPoly (p1hiCen u).C.W hr) τ hτ)
    (p1hiCen u).C.W (p1olbFb (p1hiCen u).C)
  Rep := (p1kwSB T (p1hiCen u) hr fun x => p1hsMap (p1hiCen u) R p1zfd (τ x)).Rep
  g x := ⟨ULift.up (if h : ∃ w, P1kwMod T (p1hiCen u).C (ULift.down x).1 w
      (p1hsMap (p1hiCen u) R p1zfd (τ x)) ((p1hsMap (p1hiCen u) R p1zfd (τ x)).dbar jStd)
      then h.choose else 0), Submodule.mem_top⟩

theorem p1kwSBd_toB : (p1kwSBd T u hR hr τ hτ).toB =
    p1kwSB T (p1hiCen u) hr fun x => p1hsMap (p1hiCen u) R p1zfd (τ x) := rfl

variable {T u hR hr τ hτ} in
/-- **The section represents `∂̄`** when `∂̄` has a representing vector. -/
theorem p1kwSBd_rep (x : p1ggcO (p1hiCen u).C.W r) (h : ∃ w, P1kwMod T (p1hiCen u).C x.down.1 w
      (p1hsMap (p1hiCen u) R p1zfd (τ x)) ((p1hsMap (p1hiCen u) R p1zfd (τ x)).dbar jStd)) :
    (p1kwSBd (Q := Q) T u hR hr τ hτ).Rep ((p1kwSBd (Q := Q) T u hR hr τ hτ).sec x)
      (((p1kjPull (p1hiFam (Q := Q) (.sm u R hR)) (p1ggcPoly (p1hiCen u).C.W hr) τ hτ).obj
        ((p1kwSBd (Q := Q) T u hR hr τ hτ).D.p ((p1kwSBd (Q := Q) T u hR hr τ hτ).sec x))).1.dbar
          jStd) := by
  have h1 := h.choose_spec
  have e : (p1kwSBd (Q := Q) T u hR hr τ hτ).sec x = p1olbMk x h.choose := by
    refine (p1kwSBd (Q := Q) T u hR hr τ hτ).D.ext
      ((p1kwSBd (Q := Q) T u hR hr τ hτ).D.p_lift x _) ?_
    refine ((p1kwSBd (Q := Q) T u hR hr τ hτ).D.ι_lift x _).trans ?_
    exact congrArg ULift.up (dif_pos h)
  rw [e]
  exact h1

variable (Q) in
/-- **The memoir's bundle chart at a smooth map** `u` with the radius `r`, for the local addition `L`
and the trivialisation `Γ`: a chart of Definition 3.9 (`GWMemoir.P1kjChartS`) together with the
trivial bundle whose vector `ξ` over `η` is the form `Γ(ex(u, η), ξ)`. -/
def P1kwChartS (r : ℝ) (X : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (R : ℝ) (hR : 0 < R) (hr : 0 < r)
    (τ : p1ggcO (p1hiCen u).C.W r → (p1hiFam (Q := Q) (.sm u R hR)).O) (hτ : Injective τ),
    X = ⟨_, p1kwSBd T u hR hr τ hτ⟩ ∧
    (∃ g, (p1ggcPoly (p1hiCen u).C.W hr).IsScDiffeoOn (p1hiFam (Q := Q) (.sm u R hR)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1ggcO (p1hiCen u).C.W r,
      ((p1hiFam (Q := Q) (.sm u R hR)).obj (τ q)).1.dom = sphere3 ∧
      HEq ((p1hiFam (Q := Q) (.sm u R hR)).obj (τ q)).1.u
        (fun y : S2 => L.ex ⟨u.1 y, p1g20Sec (p1hiCen u).C q.down.1 y⟩)

/-- The chart under a bundle chart is a chart of Definition 3.9. -/
theorem P1kwChartS.chart {X : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ} (h : P1kwChartS Q T u r X) :
    P1kjChartS Q L u r X.1 := by
  obtain ⟨R, hR, hr, τ, hτ, rfl, hd, h⟩ := h
  exact ⟨R, hR, hr, τ, hτ, rfl, hd, h⟩

variable (Q) in
/-- **Existence for all small radii.** -/
theorem p1kwS_exists : ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ X, P1kwChartS Q T u r X := by
  obtain ⟨ε, hε, H⟩ := p1kjS_exists (Q := Q) L u
  refine ⟨ε, hε, fun r hr hle => ?_⟩
  obtain ⟨Ψ, R, hR, hr, τ, hτ, -, hd, h⟩ := H r hr hle
  exact ⟨_, R, hR, hr, τ, hτ, rfl, hd, h⟩

variable (Q) in
/-- **The memoir's bundle charts at a smooth map are strongly compatible with `W`**: for all small
radii `r` the bundle chart is comparable, with forms, with a chart of the bundle family of `W` whose
base contains it as an open subset, and its section represents `∂̄`. -/
theorem p1kwS_loc : ∃ ε > 0, ∀ r ≤ ε, ∀ X, P1kwChartS Q T u r X →
    ∃ (i : P1hiIdx B Q) (τ : X.1.O → (p1hiFam i).O), Injective τ ∧
      (∀ q, X.1.obj q = (p1hiFam i).obj (τ q)) ∧
      (∀ q, P1zbLocAt X.2.toB (p1keBd i).toB q (τ q)) ∧
      ∀ q, X.2.Rep (X.2.sec q) ((X.1.obj (X.2.D.p (X.2.sec q))).1.dbar jStd) := by
  obtain ⟨ε, hε, A, A', H⟩ := p1kwSm_exists T (p1hiCen u)
  refine ⟨ε, hε, fun r hle X hX => ?_⟩
  obtain ⟨R, hR, hr, τ, hτ, rfl, ⟨g, hd⟩, h⟩ := hX
  have hs := H r R p1zfd hr hR hle τ g (fun x y => congrFun (eq_of_heq (h x).2) y) hd
  refine ⟨.sm u R hR, τ, hτ, fun q => rfl, hs.loc, fun q => ?_⟩
  exact p1kwSBd_rep (Q := Q) (hτ := hτ) q ⟨_, hs.dbar q⟩

end Data

end GWMemoir
