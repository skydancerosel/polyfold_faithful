import GWMemoir.P1BunV4

/-!
# The two fibre maps at a glued point from the data of the gluing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

* `P1bvgPt`: the data at one point: the stable map is `M_c ∘ G ∘ Θ` in the coordinates of `S²`, the
  forms of the fibre are the values of a map `Fm` on the forms along the stable map, and `Fm` is
  compatible with the fibre maps of the gluing;
* `p1bvg_mz_anti`: `(dM_p Γ_ξ)⁻¹ ζ` is anti-linear along the identity;
* `P1bvgPt.out`, `P1bvgPt.into`: the two fibre maps carry the forms of the fibre to the forms along
  the sections near the identity and back;
* **`p1bvg_side`**: both maps near `u₀`, given by ambient sc-smooth maps.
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

/-- `(dM_p Γ_ξ)⁻¹ ζ` is anti-linear along the identity for `ζ` anti-linear along `M_p ∘ ex(ξ)`. -/
theorem p1bvg_mz_anti {p : p1Conf3} {ξ : Section E2 sphere3} {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2)
    (hK' : ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2)
    {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) y) :
    IsAntiOff jStd sphere3 ncMU (p1bu1Mz Ki ζ) := by
  intro y _
  change S2 at y
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have hLJ : ∀ w, p1bvLS p ξ y (jStd.J y w) =
      jStd.J (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) (p1bvLS p ξ y w) := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w)
      (p1bz10_tr_J (p1MobAut p) ncM_localAddition (ncMU y) (ξ y))
  have h1 : ∀ w, p1bvLS p ξ y (Ki y w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (hK y)
  have h2 : ∀ w, Ki y (p1bvLS p ξ y w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (hK' y)
  have hKJ : ∀ w, jStd.J y (Ki y w) =
      Ki y (jStd.J (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) w) := fun w => by
    rw [← h2 (jStd.J y (Ki y w)), hLJ, h1]
  have h3 : jStd.J (p1Mob p (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)) (ζ y v) =
      -(ζ y (jStdMap y v)) := congrArg (fun T : E2 →L[ℝ] E2 => T v) (hz y)
  change jStd.J y (Ki y (ζ y v)) = -(Ki y (ζ y (jStdMap y v)))
  rw [hKJ, h3, map_neg]

/-- Transports of `M_p ∘ ex_id` along sections have two-sided inverses. -/
lemma p1bvg_exists_Ki (p : p1Conf3) (ξ : Section E2 sphere3) :
    ∃ Ki : S2 → E2 →L[ℝ] E2,
      (∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) ∧
      ∀ y, (Ki y).comp (p1bvLS p ξ y) = ContinuousLinearMap.id ℝ E2 := by
  choose Ki h using fun y : S2 => p1bz10_tr (p1MobAut p) ncM_localAddition (ncMU y) (ξ y)
    (p1bvg_isUnit_transport _ _)
  exact ⟨Ki, fun y => (h y).1, fun y => (h y).2⟩

section Pt

variable {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach} {d : ℝ}

/-- **The data of a glued point.** -/
structure P1bvgPt (Rp : Form E2 X → Y 0 → Prop) (An : Form E2 X → Prop)
    (dn : Form E2 X → Form E2 twoSpheres) (up : Form E2 twoSpheres → Form E2 X)
    (PY : Y 0 → Y 0) (c : p1Conf3) (a : ℂ) (Θ : S2D) (η : Section E2 twoSpheres)
    (α : StableMap omS2 3 3 d) {L : Type 1} (rd : L → Y 0) (RpR : L → Form E2 α.dom → Prop)
    (E : S2D) (Fm : Form E2 sphere3 → Form E2 X) (An₀ : Form E2 sphere3 → Prop) : Prop where
  ha : a ∈ t4kΛ
  hol : P1BvgHol Θ
  dom : Nonempty (α.dom.Iso sphere3)
  u_eq : ∀ (φ : α.dom.Iso sphere3) y, α.u (φ.symm.φ y) = p1Mob c (p1bu1G a η (Θ y))
  out : ∀ (φ : α.dom.Iso sphere3) v ζ, RpR v ζ → ∃ ζ₀, An₀ ζ₀ ∧ Rp (Fm ζ₀) (rd v) ∧
    (φ.symm.pullbackForm ζ : Form E2 sphere3) = zwPull E ζ₀
  into : ∀ (φ : α.dom.Iso sphere3) v ζ, (∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
      sphere3.antiLinearForms jStd (α.u (φ.symm.φ y)) y) →
    (∀ ζ₀, An₀ ζ₀ → zwPull E ζ₀ = (φ.symm.pullbackForm ζ : Form E2 sphere3) →
      Rp (Fm ζ₀) (rd v)) → RpR v ζ
  anti : ∀ ζ₀, An₀ ζ₀ → ∀ y : S2, zwPull E ζ₀ y ∈
    sphere3.antiLinearForms jStd (p1Mob c (p1bu1G a η (Θ y))) y
  Fm_anti : ∀ {χ : S2D} {p : p1Conf3} {ξ : Section E2 sphere3}
    (_ : P1BvtBase a (χ.symm.trans Θ) η (p1bu1Aut c p) ξ), ∀ ζ₀, An₀ ζ₀ → An (Fm ζ₀)
  na : ∀ {χ : S2D} {p : p1Conf3} {ξ : Section E2 sphere3}
    (H : P1BvtBase a (χ.symm.trans Θ) η (p1bu1Aut c p) ξ) {Ki : S2 → E2 →L[ℝ] E2},
    (∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) →
    ∀ ζ₀, p1bvtNA H (dn (Fm ζ₀)) = p1bu1Mz Ki (zwPull χ.symm (zwPull E ζ₀))
  nb : ∀ {χ : S2D} {p : p1Conf3} {ξ : Section E2 sphere3}
    (H : P1BvtBase a (χ.symm.trans Θ) η (p1bu1Aut c p) ξ) {Ki : S2 → E2 →L[ℝ] E2},
    (∀ y, (p1bvLS p ξ y).comp (Ki y) = ContinuousLinearMap.id ℝ E2) →
    ∀ ζ₀, up (p1bvtNB H (p1bu1Mz Ki (zwPull χ.symm (zwPull E ζ₀)))) = Fm ζ₀
  proj : ∀ {χ : S2D} {p : p1Conf3} {ξ : Section E2 sphere3}
    (H : P1BvtBase a (χ.symm.trans Θ) η (p1bu1Aut c p) ξ) (ϖ : Form E2 sphere3) (w : Y 0),
    Rp (up (p1bvtNB H ϖ)) w → PY w = w

variable {Rp : Form E2 X → Y 0 → Prop} {An : Form E2 X → Prop}
  {dn : Form E2 X → Form E2 twoSpheres} {up : Form E2 twoSpheres → Form E2 X}
  {PY : Y 0 → Y 0} {c : p1Conf3} {a : ℂ} {Θ : S2D} {η : Section E2 twoSpheres}
  {α : StableMap omS2 3 3 d} {L : Type 1} {rd : L → Y 0} {RpR : L → Form E2 α.dom → Prop}
  {E : S2D} {Fm : Form E2 sphere3 → Form E2 X} {An₀ : Form E2 sphere3 → Prop}
  (K : P1bvgPt Rp An dn up PY c a Θ η α rd RpR E Fm An₀)
  {χ : S2D} (hχ : P1BvgHol χ) {p : p1Conf3}
  {A' : SectionAtlas (E := E2) sphere3 ncMU} {hA' : DiscsInCharts A'} {δs : ℕ → ℝ}
  {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

include K

/-- `T = M_p⁻¹ M_c G Θ`. -/
lemma P1bvgPt.T_eq (φ : α.dom.Iso sphere3) (y : S2) :
    p1bvgT p φ y = p1Mob (p1bvgConf c p) (p1bu1G a η (Θ y)) := by
  rw [p1bvgConf_mob, ← K.u_eq φ y]
  rfl

include hχ

/-- The base data. -/
lemma P1bvgPt.base (φ : α.dom.Iso sphere3) (hh : ∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y)) :
    P1BvtBase a (χ.symm.trans Θ) η (p1bu1Aut c p) (p1bvgXi χ (p1bvgT p φ)) :=
  p1bvg_base hχ K.ha K.hol (K.T_eq φ) hh

/-- The forms along `α` pulled back by `χ⁻¹` are anti-linear along `M_p ∘ ex(ξ)`. -/
lemma P1bvgPt.pull_anti (φ : α.dom.Iso sphere3) (hh : ∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y))
    {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (α.u (φ.symm.φ y)) y) (y : S2) :
    zwPull χ.symm ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob p (ncM_localAddition.ex ⟨ncMU y, p1bvgXi χ (p1bvgT p φ) y⟩)) y := by
  rw [p1bvgXi_ex hh, p1bvgT, p1Mob_p1MobInv]
  exact zy_anti_pull jStd _ χ.symm hχ.symm (hz _)

/-- **From the fibre to the forms along `ξ`.** -/
theorem P1bvgPt.out_mod (φ : α.dom.Iso sphere3) (hh : ∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y))
    {T : Y 0 → (s2FibSc jStd hA' δs h0s hmonos) 0}
    (hT : ∀ F w, An F → Rp F w → IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bvtNA (K.base hχ φ hh) (dn F)) (T w).1) {v : L} {ζ : Form E2 α.dom} (hv : RpR v ζ) :
    P1bvgMod χ p hA' δs h0s hmonos (T (rd v)) α ζ := by
  obtain ⟨ζ₀, h1, h2, h3⟩ := K.out φ v ζ hv
  obtain ⟨Ki, hK, hK'⟩ := p1bvg_exists_Ki p (p1bvgXi χ (p1bvgT p φ))
  refine ⟨φ, hh, Ki, hK, hK', fun y => ?_, ?_⟩
  · rw [h3, K.u_eq φ y]; exact K.anti ζ₀ h1 y
  · rw [h3, ← K.na (K.base hχ φ hh) hK]
    exact hT _ _ (K.Fm_anti (K.base hχ φ hh) ζ₀ h1) h2

/-- **From the forms along `ξ` to the fibre.** -/
theorem P1bvgPt.into_mod {T : (s2FibSc jStd hA' δs h0s hmonos) 0 → Y 0}
    (hT : ∀ (φ : α.dom.Iso sphere3) (hh : ∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y))
      (ϖ : Form E2 sphere3) (w : (s2FibSc jStd hA' δs h0s hmonos) 0),
      IsAntiOff jStd sphere3 ncMU ϖ →
      IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
      Rp (up (p1bvtNB (K.base hχ φ hh) ϖ)) (T w))
    {w : (s2FibSc jStd hA' δs h0s hmonos) 0} {ζ : Form E2 α.dom}
    (hw : P1bvgMod χ p hA' δs h0s hmonos w α ζ) :
    PY (T w) = T w ∧ ∀ v, rd v = T w → RpR v ζ := by
  obtain ⟨φ, hh, Ki, hK, hK', hz, hr⟩ := hw
  have h := hT φ hh _ w (p1bvg_mz_anti hK hK' (K.pull_anti hχ φ hh hz)) hr
  refine ⟨K.proj (K.base hχ φ hh) _ _ h, fun v hv => K.into φ v ζ hz fun ζ₀ _ e => ?_⟩
  rw [hv, ← K.nb (K.base hχ φ hh) hK ζ₀, e]
  exact h

end Pt

section Side

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {d : ℕ} {m₀ : ℕ} {X : NodalSurface m₀} {Y : ScBanach} {Rp : Form E2 X → Y 0 → Prop}
  {An : Form E2 X → Prop} {dα : ℝ}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **Both fibre maps near `u₀`.** -/
theorem p1bvg_side {χ : S2D} (hχ : P1BvgHol χ) (c p : p1Conf3)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A') (GS : GlueData A')
    -- the parameters
    {πa : (Fin d → ℝ) → ℂ} {πΘ : (Fin d → ℝ) → S2D} {αp : V → ℂ} {Θ : V → S2D}
    {dn : V → Form E2 X → Form E2 twoSpheres} {up : V → Form E2 twoSpheres → Form E2 X}
    {u₀ : (parDom V W) 0} {G S : Set ((parDom V W) 0)} (hG : IsOpen G) (hu₀ : u₀ ∈ G)
    (hu₀S : u₀ ∈ S)
    {l : (parDom V W) 0 → (Fin d → ℝ)}
    (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const (Fin d → ℝ)) G l)
    (hl₀ : l u₀ ≠ 0) (hla : ∀ u ∈ G, u ∈ S → πa (l u) = αp u.1)
    (hlΘ : ∀ u ∈ G, u ∈ S → πΘ (l u) = Θ u.1)
    (hsa : ∀ᶠ l' in 𝓝 (l u₀), πa l' ∈ t4kΛ ∧ ∀ y : S2,
      ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun q : (Fin d → ℝ) × S2 => πΘ q.1 q.2) (l', y))
    -- the points
    {η : (parDom V W) 0 → Section E2 twoSpheres} {T : (parDom V W) 0 → S2 → S2}
    (haΛ : ∀ u ∈ G, u ∈ S → αp u.1 ∈ t4kΛ) (hΘh : ∀ u ∈ G, u ∈ S → P1BvgHol (Θ u.1))
    (hT : ∀ u ∈ G, u ∈ S → ∀ y, T u y = p1Mob (p1bvgConf c p) (p1bu1G (αp u.1) (η u) (Θ u.1 y)))
    (hTc : ∀ u ∈ G, u ∈ S → Continuous (T u)) (hh : ∀ u ∈ G, u ∈ S → ∀ y, T u y ∈ ncM_hemi (χ y))
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt (χ : S2 → S2) As)
    {F : (parDom V W) 0 → (blocks (reAtlasD (χ : S2 → S2) As hDu) δs h0s hmonos) 0}
    (hF : IsScSmooth (E := parDom V W) (F := blocks (reAtlasD (χ : S2 → S2) As hDu) δs h0s hmonos)
      G F)
    (hr : ∀ u ∈ G, u ∈ S →
      IsRep (A := reAtlasD (χ : S2 → S2) As hDu) (p1g6Eta χ (T u)) (F u))
    (hw : ∀ i, ∀ q ∈ KP, T u₀ (χ.symm ((extChartAt 𝓘(ℝ, E2) (A'.center i)).symm
        (sphere3.place (A'.center i) (A'.ε i) q))) ∈ (extChartAt 𝓘(ℝ, E2) (A'.center i)).source)
    -- the operators
    (O : P1BvgOps (As := A') δs h0s hmonos Y Rp An αp Θ dn up u₀.1)
    (hup : ∀ v F F', up v (F + F') = up v F + up v F')
    (hadd : ∀ F F' x x', Rp F x → Rp F' x' → Rp (F + F') (x + x'))
    (hdn : ∀ v ∈ O.B, ∀ F, An F → αp v ∈ t4kΛ →
      IsAntiOff jStd sphTree2.X ntCentre2.fold (dn v F : Form E2 sphTree2.X)) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧
      ∃ (A : (parDom V W) 0 → Y 0 →L[ℝ] (s2FibSc jStd hA' δs h0s hmonos) 0)
        (Bm : (parDom V W) 0 → (s2FibSc jStd hA' δs h0s hmonos) 0 →L[ℝ] Y 0),
      P1BvFib G' A ∧ P1BvFib G' Bm ∧ ∀ u ∈ G', u ∈ S →
        ∀ {PY : Y 0 → Y 0} {α : StableMap omS2 3 3 dα} {L : Type 1} {rd : L → Y 0}
          {RpR : L → Form E2 α.dom → Prop} {E : S2D} {Fm : Form E2 sphere3 → Form E2 X}
          {An₀ : Form E2 sphere3 → Prop},
        P1bvgPt Rp An (dn u.1) (up u.1) PY c (αp u.1) (Θ u.1) (η u) α rd RpR E Fm An₀ →
        (∀ v ζ, RpR v ζ → P1bvgMod χ p hA' δs h0s hmonos (A u (rd v)) α ζ) ∧
        ∀ w ζ, P1bvgMod χ p hA' δs h0s hmonos w α ζ →
          PY (Bm u w) = Bm u w ∧ ∀ v, rd v = Bm u w → RpR v ζ := by
  obtain ⟨G', h1, h2, h3, A, Bm, h4, h5, h6⟩ := p1bvg_core hχ c p hA' GS hG hu₀ hu₀S hls hl₀ hla hlΘ
    hsa haΛ hΘh hT hTc hh hDu hF hr hw O hup hadd
    hdn
  refine ⟨G', h1, h2, A, Bm, h4, h5, fun u hu hS PY α L rd RpR E Fm An₀ k => ?_⟩
  have e : ∀ φ : α.dom.Iso sphere3, p1bvgT p φ = T u := fun φ => funext fun y =>
    (k.T_eq φ y).trans (hT u (h3 hu) hS y).symm
  have hall : ∀ T' : S2 → S2, T' = T u → ∀ H : P1BvtBase (αp u.1) (χ.symm.trans (Θ u.1)) (η u)
      (p1bu1Aut c p) (p1bvgXi χ T'),
      (∀ F w, An F → Rp F w → IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos)
        (p1bvtNA H (dn u.1 F)) (A u w).1) ∧
      (∀ (ϖ : Form E2 sphere3) (w : (s2FibSc jStd hA' δs h0s hmonos) 0),
        IsAntiOff jStd sphere3 ncMU ϖ →
        IsFormRep (A := A') (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
        Rp (up u.1 (p1bvtNB H ϖ)) (Bm u w)) := by
    rintro _ rfl
    exact h6 u hu hS
  refine ⟨fun v ζ hv => ?_, fun w ζ hw => ?_⟩
  · obtain ⟨φ⟩ := k.dom
    have hh' : ∀ y, p1bvgT p φ y ∈ ncM_hemi (χ y) := by rw [e φ]; exact hh u (h3 hu) hS
    refine k.out_mod hχ φ hh' (T := fun w => A u w) (fun F w hF hw => ?_) hv
    have h := hall _ (e φ) (k.base hχ φ hh')
    exact h.1 F w hF hw
  · refine k.into_mod hχ (T := fun w => Bm u w) (fun φ hh' ϖ w hϖ hr => ?_) hw
    have h := hall _ (e φ) (k.base hχ φ hh')
    exact h.2 ϖ w hϖ hr

end Side

end GWMemoir
