import GWMemoir.P1Zf6

/-!
# A local chart into the model at a smooth centre at every point of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75), for genus `0`, three marked points and `Q = S²`.

At a point `z₀ = (p₀, ξ₀)` of the smooth chart `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)`, of any radius, atlas
and weights, choose a smooth map `u` with `Ψ_sm(z₀)(y)` in the open hemisphere of `u(y)` for every
`y`.  The transition into the model at `u` is

  `(p, ξ) ↦ ex_u⁻¹ ∘ M_p ∘ ex_id(ξ)`,

with inverse `v ↦ (p, ex_id⁻¹ ∘ M_p⁻¹ ∘ ex(u, v))`, `pᵢ = ex(u(eᵢ), v(eᵢ))`.  Both are sc-smooth by
the change of centre with a parameter (`GWMemoir.P1Zf5`).

* `p1zf_rep_sm`: `Ψ_sm(z)` is represented at the section `ex_u⁻¹ ∘ Ψ_sm(z)`;
* **`p1zf_sm_fwd`**, **`p1zf_sm_inv`**: the two halves;
* **`p1zf_sm_chartAt`**: every point of the smooth chart has a local chart into the model at a
  smooth centre (`P1gcChartAt`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The inclusion of `H₀`** into the section space. -/
def p1zfInc {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ScOperator (p1H0 hA δ h0 hmono) (s2SecSc hA δ h0 hmono) where
  lvl m := ((s2SecSc hA δ h0 hmono).levelSub (p1H0Sub hA δ h0 hmono) m).subtypeL
  incl_comm _ _ := rfl

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {hA : DiscsInCharts A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {r : ℝ} (hr : 0 < r) (hrR : r ≤ p1SmRad hA δ h0 hmono) {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (h₁ : p1SmOb hA δ h0 hmono hrR d ⊆ ⋃ i, Ob i)

local notation "Ψs" => p1ssLift hr hrR h₁ (haut := haut)

/-- The map of the object at `z`. -/
abbrev p1zfV (z : p1SmO hA δ h0 hmono r) : S2 → S2 :=
  p1SmU hA δ h0 hmono z.1 (p1ssXi hA δ h0 hmono z)

/-- **The object at `z` is represented at `C` at every point whose section `v` has
`ex(u, v) = Ψ_sm(z)`.** -/
theorem p1zf_rep_sm (C : P1ggCentre) {R : ℝ} (z : (Ψs).O) (x : p1ggcO C.W R)
    (h : ∀ y, ncM_localAddition.ex ⟨C.u y, p1g20Sec C x.down.1 y⟩ = p1zfV z y) :
    p1ggcRep C R ((Ψs).obj z).1 x := by
  have hs := p1g20Sec_spec C x.down.1
  refine ⟨⟨_, hs⟩, NodalSurface.Iso.refl sphere3, fun η hc hr' y => ?_⟩
  rw [← p1g20Sec_eq hc hr']
  exact h y

/-- **The forward half.** -/
theorem p1zf_sm_fwd (z₀ : (Ψs).O) {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hD₀ : DiscsInChartsAt ncMU As)
    (hDu : DiscsInChartsAt u As) (hh : ∀ y, p1zfV z₀ y ∈ ncM_hemi (u y)) :
    ∃ (R : ℝ) (hR : 0 < R) (W : Set (Ψs).O) (τ : (Ψs).O → p1ggcO (p1g14C hu As hDu δ h0 hmono).W R),
      z₀ ∈ W ∧ (Ψs).P.IsScSmoothOn (p1ggcPoly (p1g14C hu As hDu δ h0 hmono).W hR) τ W ∧
      ∀ z ∈ W, ∀ y, ncM_localAddition.ex
        ⟨u y, p1g20Sec (p1g14C hu As hDu δ h0 hmono) (τ z).down.1 y⟩ = p1zfV z y := by
  set C := p1g14C hu As hDu δ h0 hmono with hC
  set C₁ := p1g14C contMDiff_ncMU As hD₀ δ h0 hmono with hC₁
  set C₀ := p1zfCi hA δ h0 hmono with hC₀
  set p₀ := z₀.1 with hp₀
  -- the input `(l, v)` of `(ψ(p), ξ)`
  set G₀ : (p1H0 hA δ h0 hmono) 0 → C₁.W 0 := fun ξ => p1g10F C₀ C₁ p1zf_half ξ.1 with hG₀
  have hGsec : ∀ ξ, p1g20Sec C₁ (G₀ ξ) = p1H0Sec hA δ h0 hmono ξ.1 := fun ξ =>
    (p1zf_chgAtlas_sec C₀ C₁ rfl ξ.1).trans (p1zfCi_sec hA δ h0 hmono ξ.1)
  set In : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
      (p1zfEp contMDiff_ncMU hD₀ δ h0 hmono) 0 := fun x => (p1zfLp x.1, G₀ x.2) with hIn
  have hInS : IsScSmooth (E := (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono))
      (F := p1zfEp contMDiff_ncMU hD₀ δ h0 hmono) univ In := by
    have hOd := isScDomain_univ ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono))
    have h1 := IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst p1zfLp).isScSmooth (isScDomain_univ _))
      ((ScBanach.fstOp (ScBanach.const (E2 × E2 × E2)) (p1H0 hA δ h0 hmono)).isScSmooth hOd)
      (mapsTo_univ _ _)
    have h2 := IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1zfInc hA δ h0 hmono).isScSmooth (isScDomain_univ _))
      ((ScBanach.sndOp (ScBanach.const (E2 × E2 × E2)) (p1H0 hA δ h0 hmono)).isScSmooth hOd)
      (mapsTo_univ _ _)
    have h3 := IsScSmooth.comp hOd (isScDomain_univ _) (isScSmooth_p1g10F C₀ C₁ p1zf_half) h2
      (mapsTo_univ _ _)
    exact h1.scPair hOd h3
  -- the map of a point
  have hU : ∀ z : (Ψs).O, z.1 ∈ (extChartAt p1I3 p₀).source →
      p1zfU contMDiff_ncMU hD₀ δ h0 hmono (p1zfFp p₀) (In (p1zfCrd p₀ z)) = p1zfV z := by
    intro z hz
    funext y
    change p1Mob ((extChartAt p1I3 p₀).symm (p1zfMp (p1zfLp (extChartAt p1I3 p₀ z.1))))
      (ncM_localAddition.ex ⟨y, p1g20Sec C₁ (G₀ (p1ssXi hA δ h0 hmono z)) y⟩) = _
    rw [p1zfMp_Lp, (extChartAt p1I3 p₀).left_inv hz, hGsec]
    rfl
  have hz₀s : z₀.1 ∈ (extChartAt p1I3 p₀).source := mem_extChartAt_source (I := p1I3) p₀
  have hl₀ : ((In (p1zfCrd p₀ z₀)).1 : P1zfL) ∈ p1zfLamP p₀ := by
    change p1zfMp (p1zfLp (extChartAt p1I3 p₀ z₀.1)) ∈ (extChartAt p1I3 p₀).target
    rw [p1zfMp_Lp]
    exact (extChartAt p1I3 p₀).map_source hz₀s
  obtain ⟨Φ, hΦ, U, hUo, hU₀, hUr⟩ := p1zf_param contMDiff_ncMU hu hD₀ hDu δ h0 hmono
    (isOpen_p1zfLamP p₀) (p1zf_fam_mob p₀) hl₀ (fun y => by rw [hU z₀ hz₀s]; exact hh y)
  set Ft : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 → C.W 0 :=
    fun x => Φ (In x) with hFt
  have hFtS : IsScSmooth (E := (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono))
      (F := C.W) univ Ft :=
    hΦ.comp (isScDomain_univ _) (isScDomain_univ _) hInS (mapsTo_univ _ _)
  have hFtc : Continuous Ft := continuousOn_univ.1 (hFtS 0).continuousOn_base
  have hInc : Continuous In := continuousOn_univ.1 (hInS 0).continuousOn_base
  set R := ‖Ft (p1zfCrd p₀ z₀)‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  set O' : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0) :=
    In ⁻¹' U ∩ Ft ⁻¹' ball 0 R with hO'
  have hO'o : IsOpen O' := (hUo.preimage hInc).inter (isOpen_ball.preimage hFtc)
  set τ : (Ψs).O → p1ggcO C.W R := fun z =>
    if hq : ‖Ft (p1zfCrd p₀ z)‖ < R then ULift.up ⟨Ft (p1zfCrd p₀ z), mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hR⟩ with hτdef
  have hτ : ∀ z ∈ p1zfDom r p₀ O', (τ z).down.1 = Ft (p1zfCrd p₀ z) := fun z hz => by
    have h : ‖Ft (p1zfCrd p₀ z)‖ < R := mem_ball_zero_iff.1 hz.2.2
    simp only [hτdef, dif_pos h]
  refine ⟨R, hR, p1zfDom r p₀ O', τ, ⟨hz₀s, hU₀, ?_⟩, ?_, fun z hz y => ?_⟩
  · rw [mem_preimage, mem_ball_zero_iff, hRdef]; linarith
  · exact p1zf_sm_out hr _ _ p₀ hO'o (hFtS.of_subset
      (univ_inter O' ▸ (isScDomain_univ _).inter_isOpen hO'o) (subset_univ _)) hτ
  · obtain ⟨-, hh', hc, hr'⟩ := hUr _ hz.2.1
    rw [hτ z hz]
    have e : p1g20Sec C (Ft (p1zfCrd p₀ z)) =
        p1g6Eta u (p1zfU contMDiff_ncMU hD₀ δ h0 hmono (p1zfFp p₀) (In (p1zfCrd p₀ z))) :=
      p1g20Sec_eq hc hr'
    rw [e]
    exact (p1g6_ex_eta hh' y).trans (congrFun (hU z hz.1) y)

/-- **The inverse half.** -/
theorem p1zf_sm_inv (z₀ : (Ψs).O) {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hD₀ : DiscsInChartsAt ncMU As)
    (hDu : DiscsInChartsAt u As) {R : ℝ} (hR : 0 < R)
    (x₀ : p1ggcO (p1g14C hu As hDu δ h0 hmono).W R)
    (hx₀ : ∀ y, ncM_localAddition.ex
      ⟨u y, p1g20Sec (p1g14C hu As hDu δ h0 hmono) x₀.down.1 y⟩ = p1zfV z₀ y) :
    ∃ (Z : Set (p1ggcO (p1g14C hu As hDu δ h0 hmono).W R))
      (G : p1ggcO (p1g14C hu As hDu δ h0 hmono).W R → (Ψs).O),
      x₀ ∈ Z ∧ (p1ggcPoly (p1g14C hu As hDu δ h0 hmono).W hR).IsScSmoothOn (Ψs).P G Z ∧
      ∀ x ∈ Z, ∀ y, ncM_localAddition.ex
        ⟨u y, p1g20Sec (p1g14C hu As hDu δ h0 hmono) x.down.1 y⟩ = p1zfV (G x) y := by
  revert x₀
  set C := p1g14C hu As hDu δ h0 hmono with hC
  intro x₀ hx₀
  set C₁ := p1g14C contMDiff_ncMU As hD₀ δ h0 hmono with hC₁
  set C₀ := p1zfCi hA δ h0 hmono with hC₀
  set w : C.W 0 → (Fin 3 → E2) := fun v => p1zfEv C v with hw
  set In : C.W 0 → (p1zfEp hu hDu δ h0 hmono) 0 := fun v => (p1zfLw (w v), v) with hIn
  have hInS : IsScSmooth (E := C.W) (F := p1zfEp hu hDu δ h0 hmono) univ In :=
    (p1zfEvSc C p1zfLw).isScSmooth (isScDomain_univ _)
  have hU : ∀ v : C.W 0, p1zfU hu hDu δ h0 hmono (p1zfFw u) (In v) = fun y =>
      p1MobInv (p1zfConf u (w v)) (ncM_localAddition.ex ⟨u y, p1g20Sec C v y⟩) := by
    intro v
    funext y
    change p1MobInv (p1zfConf u (p1nsEnc.symm (p1zfLw (w v))).2) _ = _
    rw [p1zfLw_symm]
  -- the point at `x₀`
  obtain ⟨ht₀, hp₀⟩ : p1zfTri u (w x₀.down.1) ∈ p1Conf3 ∧ p1zfConf u (w x₀.down.1) = z₀.1 :=
    p1zfConf_eq fun i => (hx₀ (pt i)).trans (p1SmU_eval hA δ h0 hmono z₀.1 _ i)
  have hV₀ : p1zfU hu hDu δ h0 hmono (p1zfFw u) (In x₀.down.1) =
      p1SmEx (p1H0Sec hA δ h0 hmono (p1ssXi hA δ h0 hmono z₀).1) := by
    rw [hU]
    funext y
    rw [hp₀, hx₀]
    exact p1MobInv_p1Mob _ _
  have hl₀ : ((In x₀.down.1).1 : P1zfL) ∈ p1zfLamW u := by
    change p1zfTri u (p1nsEnc.symm (p1zfLw (w x₀.down.1))).2 ∈ p1Conf3
    rw [p1zfLw_symm]; exact ht₀
  obtain ⟨Φ, hΦ, U, hUo, hU₀, hUr⟩ := p1zf_param hu contMDiff_ncMU hDu hD₀ δ h0 hmono
    (isOpen_p1zfLamW u) (p1zf_fam_mobInv u) hl₀
    (fun y => by rw [hV₀]; exact ncM_ex_mem_hemi _ _)
  -- the `H₀` component
  set X₁ : C.W 0 → C₀.W 0 := fun v => p1g10F C₁ C₀ p1zf_half (Φ (In v)) with hX₁
  have hX₁S : IsScSmooth (E := C.W) (F := C₀.W) univ X₁ :=
    (isScSmooth_p1g10F C₁ C₀ p1zf_half).comp (isScDomain_univ _) (isScDomain_univ _)
      (hΦ.comp (isScDomain_univ _) (isScDomain_univ _) hInS (mapsTo_univ _ _)) (mapsTo_univ _ _)
  set Ft : C.W 0 → (p1H0 hA δ h0 hmono) 0 := fun v => p1H0Proj hA δ h0 hmono 0 (X₁ v) with hFt
  have hFtS : IsScSmooth (E := C.W) (F := p1H0 hA δ h0 hmono) univ Ft :=
    ((p1H0Proj hA δ h0 hmono).isScSmooth (isScDomain_univ _)).comp (isScDomain_univ _)
      (isScDomain_univ _) hX₁S (mapsTo_univ _ _)
  have hFtc : Continuous Ft := continuousOn_univ.1 (hFtS 0).continuousOn_base
  have hInc : Continuous In := continuousOn_univ.1 (hInS 0).continuousOn_base
  -- the section of `X₁ v`
  have hsec : ∀ v, In v ∈ U → p1zfTri u (w v) ∈ p1Conf3 ∧
      p1SmU hA δ h0 hmono (p1zfConf u (w v)) (Ft v) = fun y =>
        ncM_localAddition.ex ⟨u y, p1g20Sec C v y⟩ := by
    intro v hv
    obtain ⟨hl, hh', hc, hr'⟩ := hUr _ hv
    have htri : p1zfTri u (w v) ∈ p1Conf3 := by
      have h : p1zfTri u (p1nsEnc.symm (p1zfLw (w v))).2 ∈ p1Conf3 := hl
      rwa [p1zfLw_symm] at h
    refine ⟨htri, ?_⟩
    have e1 : p1H0Sec hA δ h0 hmono (X₁ v) =
        p1g6Eta ncMU (p1zfU hu hDu δ h0 hmono (p1zfFw u) (In v)) :=
      ((p1zfCi_sec hA δ h0 hmono (X₁ v)).symm.trans
        (p1zf_chgAtlas_sec C₁ C₀ rfl (Φ (In v)))).trans (p1g20Sec_eq hc hr')
    have e2 : ∀ y, p1SmEx (p1H0Sec hA δ h0 hmono (X₁ v)) y =
        p1MobInv (p1zfConf u (w v)) (ncM_localAddition.ex ⟨u y, p1g20Sec C v y⟩) := fun y => by
      rw [e1]
      exact (p1g6_ex_eta hh' y).trans (congrFun (hU v) y)
    have hmem : X₁ v ∈ p1H0Sub hA δ h0 hmono := by
      refine (mem_p1H0Sub_iff hA δ h0 hmono (p1H0Sec_spec hA δ h0 hmono (X₁ v)).1
        (p1H0Sec_spec hA δ h0 hmono (X₁ v)).2).2 fun i => p1sm_ex_inj (pt i) ?_
      refine (e2 (pt i)).trans ?_
      rw [p1sm_ex_zero, ← p1zfEv_apply, ← p1zfConf_pt htri i, ← p1Mob_eval, p1MobInv_p1Mob]
    have e3 : Ft v = (⟨X₁ v, hmem⟩ : (p1H0 hA δ h0 hmono) 0) :=
      p1H0Proj_of_mem hA δ h0 hmono ⟨X₁ v, hmem⟩
    funext y
    change p1Mob _ (p1SmEx (p1H0Sec hA δ h0 hmono (Ft v).1) y) = _
    rw [e3, e2, p1Mob_p1MobInv]
  have hFt₀ : Ft x₀.down.1 = p1ssXi hA δ h0 hmono z₀ := by
    obtain ⟨-, h⟩ := hsec _ hU₀
    rw [hp₀] at h
    exact (p1SmU_injective hA δ h0 hmono (h.trans (funext hx₀))).2
  -- the open set
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.isOpen_iff.1 (isOpen_p1zfTri (u := u)) _ ht₀
  let φb : ContDiffBump (0 : Fin 3 → E2) := ⟨R₂ / 4, R₂ / 2, by positivity, by linarith⟩
  have hφs : ball (w x₀.down.1) φb.rOut ⊆ {w | p1zfTri u w ∈ p1Conf3} :=
    (ball_subset_ball (by change R₂ / 2 ≤ R₂; linarith)).trans hR₂s
  have hπ : Continuous fun x : p1ggcO C.W R => (x.down.1 : C.W 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set Z : Set (p1ggcO C.W R) := (fun x => x.down.1) ⁻¹' (In ⁻¹' U ∩ Ft ⁻¹' ball 0 r ∩
    w ⁻¹' ball (w x₀.down.1) (R₂ / 4)) with hZ
  have hZo : IsOpen Z := (((hUo.preimage hInc).inter (isOpen_ball.preimage hFtc)).inter
    (isOpen_ball.preimage (p1zfEv C).continuous)).preimage hπ
  set G₂ : p1ggcO C.W R → ULift.{1} (p1SmB hA δ h0 hmono r) := fun x =>
    if hq : ‖Ft x.down.1‖ < r then ULift.up ⟨Ft x.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hr⟩ with hG₂
  have hG₂v : ∀ x ∈ Z, (G₂ x).down.1 = Ft x.down.1 := fun x hx => by
    have h : ‖Ft x.down.1‖ < r := mem_ball_zero_iff.1 hx.1.2
    simp only [hG₂, dif_pos h]
  set G : p1ggcO C.W R → (Ψs).O := fun x =>
    (p1zfConf u (p1nsShr φb (w x₀.down.1) (w x.down.1)), G₂ x) with hG
  have hG₁v : ∀ x ∈ Z, (G x).1 = p1zfConf u (w x.down.1) := fun x hx => by
    change p1zfConf u (p1nsShr φb (w x₀.down.1) (w x.down.1)) = _
    rw [p1nsShr_eq φb (le_of_lt (mem_ball.1 hx.2))]
  refine ⟨Z, G, ⟨⟨hU₀, ?_⟩, mem_ball_self (by linarith)⟩, ?_, fun x hx y => ?_⟩
  · rw [mem_preimage, hFt₀]; exact z₀.2.down.2
  · have hpara := p1SmO_paracompact hA δ h0 hmono hr
    have hfst : (p1ggcPoly C.W hR).IsScSmoothMap p1ConfPoly
        (fun x : p1ggcO C.W R => p1zfConf u (p1nsShr φb (w x₀.down.1) (w x.down.1))) :=
      p1cev_retract_comp (p1ggc_isScRetract_ball C.W R) ⟨0, mem_ball_self hR⟩
        (Homeomorph.refl _) (p1zfEv C)
        (G := fun w' => p1zfConf u (p1nsShr φb (w x₀.down.1) w'))
        (contMDiff_p1zfConfX φb hφs)
    have hsnd : (p1ggcPoly C.W hR).IsScSmoothOn
        (saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩) G₂ Z :=
      saC_isScSmoothOn_retract _ _ _ _ hZo (isScDomain_univ _) hFtS (fun x _ => mem_univ _) hG₂v
    exact (hfst.mono hZo (subset_univ _)).prodMk hsnd
  · obtain ⟨-, h⟩ := hsec _ hx.1.1
    change _ = p1SmU hA δ h0 hmono (G x).1 (G₂ x).down.1 y
    rw [hG₁v x hx, hG₂v x hx, h]

/-- **Every point of the smooth chart has a local chart into the model at a smooth centre**, for
every radius `r ≤ p1SmRad`, every atlas and every sequence of weights. -/
theorem p1zf_sm_chartAt (z₀ : (Ψs).O) : ∃ C : P1ggCentre, P1gcChartAt C (Ψs) z₀ := by
  have hcont : Continuous (p1zfV z₀) :=
    (contMDiff_p1Mob_left z₀.1).continuous.comp
      (p1g10_continuous_ex continuous_id (p1H0Sec_spec hA δ h0 hmono _).1)
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi hcont
  obtain ⟨As, hAs, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous hu.continuous
  have hD₀ : DiscsInChartsAt ncMU As := hAs
  set C := p1g14C hu As hDu δ h0 hmono with hC
  obtain ⟨R, hR, W, τ, hW, hτ, hτr⟩ := p1zf_sm_fwd hr hrR h₁ z₀ hu hD₀ hDu hh
  obtain ⟨Z, G, hZ, hG, hGr⟩ := p1zf_sm_inv hr hrR h₁ z₀ hu hD₀ hDu hR (τ z₀) (hτr z₀ hW)
  exact ⟨C, R, hR, p1g30_locChart_of_inv (p1ggc_rep_uniq R) (p1ggc_rep_iso R) hW hτ
    (fun z hz => p1zf_rep_sm hr hrR h₁ C z (τ z) (hτr z hz)) hZ hG
    (fun x hx => p1zf_rep_sm hr hrR h₁ C (G x) x (hGr x hx))⟩

end Sm

/-! ## The smooth chart of the family -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Every point of the smooth chart of the family has a local chart into the model at a smooth
centre.** -/
theorem p1zf_sm_chartAt_D (z : (p1g2Psi D .sm).O) :
    ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D .sm) z :=
  p1zf_sm_chartAt D.rSm_pos D.rSm_le (subset_iUnion (p1g2Ob D) .sm) z

end Glob

end GWMemoir
