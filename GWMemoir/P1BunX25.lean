import GWMemoir.P1BunX24

/-!
# The geometric fibre maps between two charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8, Theorem 1.10
(pp. 14–16) and Lemma 3.17 (pp. 72–74), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `x` be a point of `T_j` and `y` a point of `T_{j'}` with isomorphic stable maps, and `v ↦ v'` a
map of the fibres with `GWMemoir.P1bxGoal` for the domain maps `(D, C)` of the transition.

* **`p1bx25_geo_zero`**: over `a = a′ = 0`, `v'` represents the push-forward of the forms
  represented by `v`;
* **`p1bx25_geo_ne`**: the same over `a, a′ ≠ 0`, with the projection `ρ_{a′}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞
local notation "S22D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S2 ⊕ S2) (S2 ⊕ S2) ∞

/-- The isomorphism `M_e ⊔ S_μ` of the nodal domains along an equation of the cross-ratios. -/
lemma p1bx25_iso0 {l l' κ κ' : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ') (hκ : κ' = κ)
    {e : p1Conf3} (he : p1Mob e (pt 2) = pt 2) {μ : ℂ} (hμ : μ ≠ 0) (hμl : μ * l' = l) :
    ∃ g : (p1TripDom0F l' κ' h').Iso (p1TripDom0F l κ h),
      g.φ = Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) := by
  subst hκ
  exact ⟨p1ttIso0 h h' he hμ hμl, rfl⟩

/-- The pull-back along an isomorphism with underlying map `k`. -/
lemma p1bx25_pull {l l' κ κ' : ℂ} {h : P1TripLam l κ} {h' : P1TripLam l' κ'}
    (g : (p1TripDom0F l' κ' h').Iso (p1TripDom0F l κ h)) {k : S22D} (hg : g.φ = k)
    (ζ : S2 ⊕ S2 → E2 →L[ℝ] E2) :
    g.pullbackForm ζ = fun z : S2 ⊕ S2 => (ζ (k z)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) k z : E2 →L[ℝ] E2) := by
  subst hg; rfl

section Geo

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (TF : P1GBTFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) {j j' : Fin nT}
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) {x : (p1gbΨ D In h322 (.T j)).O}
  {y : (p1gbΨ D In h322 (.T j')).O}

/-- The object of `T_j` over `a = 0` with three marked points. -/
lemma p1bx25_ob (ha0 : x.down.1.1.2 p1nbJ = 0) : p1bz7Ob D (.T j) x =
    (p1bx24Ob0 In h322 x).forgetMarked p1TripLab (p1bx24_stable In h322 ha0) := by
  have key : ∀ (α : StableMap omS2 5 3 (D.CT.δ 0)) (_ : p1bz13ObT In h322 j x = α)
      (hs : ∀ y, (α.dom.forgetMarked p1TripLab).IsUnstableComponent y →
        0 < α.dom.area omS2 α.u y), p1bz7Ob D (.T j) x = α.forgetMarked p1TripLab hs := by
    rintro _ rfl _; rfl
  exact key _ (p1bx24_ob0 In h322 ha0) _

/-- **Over `a = a′ = 0`.** -/
theorem p1bx25_geo_zero (ha : x.down.1.1.2 p1nbJ = 0) (ha' : y.down.1.1.2 p1nbJ = 0)
    (hκ : D.κT j' + y.down.1.1.1 = D.κT j + x.down.1.1.1) {e : p1Conf3}
    (he : p1Mob e (pt 2) = pt 2) {Cd : S2D} {μ : ℂ} (hμ : μ ≠ 0) (hμl : μ * D.lT j' = D.lT j)
    (hCd : ∀ z, Cd z = p1ttSc hμ z)
    (hin : ∀ z, p1bxPre (ntKEta D.CT y.down.1.2) (Sum.inl z) =
      (p1bxTg (D.cT j) (D.cT j')).φ (p1bxPre (ntKEta D.CT x.down.1.2) (Sum.inl (p1Mob e z))))
    (hgh : ∀ z, p1bxPre (ntKEta D.CT y.down.1.2) (Sum.inr z) =
      (p1bxTg (D.cT j) (D.cT j')).φ (p1bxPre (ntKEta D.CT x.down.1.2) (Sum.inr (Cd z))))
    {v : (p1bcTB TF In h322 j).rep.L x} {v' : (p1bcTB TF In h322 j').rep.L y}
    (H : P1bxGoal D.CT (p1bxTg (D.cT j) (D.cT j')) (p1bxMd e) Cd (x.down.1.1.2 p1nbJ)
      (y.down.1.1.2 p1nbJ) (ntKEta D.CT x.down.1.2) (ntKEta D.CT y.down.1.2) v.1.down v'.1.down)
    (f : (p1bz7Ob D (.T j) x).Iso (p1bz7Ob D (.T j') y))
    (ζ : Form E2 (p1bz7Ob D (.T j) x).dom) (hv : (p1bz13T TF In h322 j (hrT j) x).Rep v ζ) :
    (p1bz13T TF In h322 j' (hrT j') y).Rep v' (f.symm.φ.pullbackForm ζ) := by
  obtain rfl : Cd = p1ttSc hμ := Diffeomorph.ext hCd
  obtain ⟨f₀, ζ₀, hz, hr, e₁⟩ := p1bx24_out0 TF In h322 (hrT j) ha hv f
  refine (congrArg ((p1bz13T TF In h322 j' (hrT j') y).Rep v') e₁).mpr ?_
  refine p1bx24_into0 TF In h322 (hrT j') ha' (fun f₁ ζ₁ hζ₁ => ?_) f₀
  obtain ⟨g, hg⟩ := p1bx25_iso0 (p1tuLam (D.hΛT j) (p1t1In x.down))
    (p1tuLam (D.hΛT j') (p1t1In y.down)) hκ he hμ hμl
  have hux : ∀ z : S2 ⊕ S2, (p1bx24Ob0 In h322 x).u z =
      p1Mob (D.cT j) (p1bxPre (ntKEta D.CT x.down.1.2) z) := fun z =>
    congrArg (fun η => p1Mob (D.cT j) (p1NPre p1NLoc η z)) (p1bw_kEta D.CT D.hle x.down.1.2)
  have huy : ∀ z : S2 ⊕ S2, (p1bx24Ob0 In h322 y).u z =
      p1Mob (D.cT j') (p1bxPre (ntKEta D.CT y.down.1.2) z) := fun z =>
    congrArg (fun η => p1Mob (D.cT j') (p1NPre p1NLoc η z)) (p1bw_kEta D.CT D.hle y.down.1.2)
  have hT : ∀ w, p1Mob (D.cT j') ((p1bxTg (D.cT j) (D.cT j')).φ w) = p1Mob (D.cT j) w :=
    fun w => p1Mob_p1MobInv _ _
  have hcomm : ∀ z : S2 ⊕ S2, (p1bx24Ob0 In h322 x).u
      (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z) = (p1bx24Ob0 In h322 y).u z := by
    intro z
    refine (hux _).trans (Eq.trans ?_ (huy z).symm)
    rcases z with z | z
    · rw [hin z]; exact (hT _).symm
    · rw [hgh z]; exact (hT _).symm
  let g' : ((p1bx24Ob0 In h322 y).forgetMarked p1TripLab (p1bx24_stable In h322 ha')).Iso
      ((p1bx24Ob0 In h322 x).forgetMarked p1TripLab (p1bx24_stable In h322 ha)) :=
    ⟨g, fun z => (congrArg (fun k : S22D => (p1bx24Ob0 In h322 x).u (k z)) hg).trans (hcomm z)⟩
  have hfg : f₁ = g'.symm := p1by_iso_unique (p1bx25_ob In h322 ha) f₁ g'.symm
  have hz1 : ζ₁ = fun z : S2 ⊕ S2 => (ζ₀ (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ)) z :
        E2 →L[ℝ] E2) := by
    rw [hζ₁, hfg]
    exact p1bx25_pull g hg ζ₀
  have hex : ∀ {i : Fin nT} (w : (p1gbΨ D In h322 (.T i)).O) (z : S2 ⊕ S2),
      (p1MobAut (D.cT i)).φ (D.CT.L.ex ⟨ntCentre2.fold z, ntKEta D.CT w.down.1.2 z⟩) =
        p1Mob (D.cT i) (p1bxPre (ntKEta D.CT w.down.1.2) z) := fun {i} w z => by
    have h : ntExp ntCentre2 D.CT.L (ntKEta D.CT w.down.1.2) =
        p1NPre p1NLoc (ntKEta D.CT w.down.1.2) :=
      (ntbg_exp_two D.CT (ntKEta D.CT w.down.1.2)).trans (by rw [TF.hL])
    exact congrArg (p1Mob (D.cT i)) (congrFun h z)
  have hun := (p1bzRad_spec D.CT TF.hL p1bwT_hs0
    ((p1bwT_mem In h322 j x).2.2.trans_le (hrT j))).1.unit
  refine ⟨fun z => ?_, ?_⟩
  · have hpt : (p1MobAut (D.cT j)).φ (D.CT.L.ex
        ⟨ntCentre2.fold (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z),
          ntKEta D.CT x.down.1.2 (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z)⟩) =
        (p1MobAut (D.cT j')).φ (D.CT.L.ex ⟨ntCentre2.fold z, ntKEta D.CT y.down.1.2 z⟩) :=
      (hex x _).trans ((hux _).symm.trans ((hcomm z).trans ((huy z).trans (hex y z).symm)))
    have h1 := (congrArg (fun q : S2 => ζ₀ (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z) ∈
      sphTree2.X.antiLinearForms jStd q (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z)) hpt).mp
        (hz (Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z))
    rw [hζ₁, hfg]
    have h2 : g'.φ.φ z = Diffeomorph.sumCongr (p1bxMd e) (p1ttSc hμ) z :=
      congrArg (fun k : S22D => k z) hg
    refine NodalSurface.Iso.pullbackForm_mem jStd g'.φ ?_
    exact (congrArg (fun q : S2 ⊕ S2 => ζ₀ q ∈ sphTree2.X.antiLinearForms jStd
      ((p1MobAut (D.cT j')).φ (D.CT.L.ex ⟨ntCentre2.fold z, ntKEta D.CT y.down.1.2 z⟩)) q) h2).mpr h1
  · have h3 := p1bx23_zero (C := D.CT) TF.hL (c := D.cT j) (c' := D.cT j') ha ha'
      (η := ntKEta D.CT x.down.1.2) (η' := ntKEta D.CT y.down.1.2) (D := p1bxMd e)
      (Cd := p1ttSc hμ) hin hgh hun H hz hr
    rw [hz1]
    exact h3

/-- **Over `a, a′ ≠ 0`.** -/
theorem p1bx25_geo_ne (ha : p1bvTa In h322 j x ≠ 0) (ha' : p1bvTa In h322 j' y ≠ 0) {e : p1Conf3}
    (hTh : ∀ z, p1Mob e (p1bvTΘ In h322 j' y z) = p1bvTΘ In h322 j x z) {Cd : S2D}
    {v : (p1bcTB TF In h322 j).rep.L x} {v' : (p1bcTB TF In h322 j').rep.L y}
    {w' : (ntFib D.CT) 0} (hv' : v'.1.down = p1b3Rho D.CT (fun _ => p1bvTa In h322 j' y) 0 w')
    (H : P1bxGoal D.CT (p1bxTg (D.cT j) (D.cT j')) (p1bxMd e) Cd (p1bvTa In h322 j x)
      (p1bvTa In h322 j' y) (ntKEta D.CT x.down.1.2) (ntKEta D.CT y.down.1.2) v.1.down w')
    (f : (p1bz7Ob D (.T j) x).Iso (p1bz7Ob D (.T j') y))
    (ζ : Form E2 (p1bz7Ob D (.T j) x).dom) (hv : (p1bz13T TF In h322 j (hrT j) x).Rep v ζ) :
    (p1bz13T TF In h322 j' (hrT j') y).Rep v' (f.symm.φ.pullbackForm ζ) := by
  have hΛ := p1bvg_mem_T In h322 ha
  have hΛ' := p1bvg_mem_T In h322 ha'
  obtain ⟨φ'⟩ := p1bvg_dom_T In h322 ha'
  set φ : (p1bz7Ob D (.T j) x).dom.Iso sphere3 := f.φ.trans φ' with hφ
  obtain ⟨ζ₀, ⟨hz, hr⟩, e₀⟩ := p1bx24_out TF In h322 (hrT j) ha φ hv
  have e₁ : (φ'.symm.pullbackForm (f.symm.φ.pullbackForm ζ) : Form E2 sphere3) =
      φ.symm.pullbackForm ζ := (NodalSurface.Iso.pullbackForm_trans φ'.symm f.symm.φ ζ).symm
  set Mx := p1bx24Mh In h322 x with hMx
  set My := p1bx24Mh In h322 y with hMy
  set μ : S2D := Mx.symm.trans My with hμ
  have hζ : zwPull Mx ζ₀ = zwPull My (zwPull μ.symm ζ₀) := by
    have h : My.trans μ.symm = Mx := Diffeomorph.ext fun z => by
      change Mx (My.symm (My z)) = Mx z
      rw [My.symm_apply_apply]
    rw [← zwPull_trans, h]
  have hu : ∀ q, p1bvTU In h322 j' y (μ q) = p1bvTU In h322 j x q := fun q => by
    obtain ⟨w, rfl⟩ : ∃ w, Mx w = q := ⟨Mx.symm q, Mx.apply_symm_apply q⟩
    have h1 : μ (Mx w) = My w := congrArg My (Mx.symm_apply_apply w)
    rw [h1]
    refine (p1bx24_u In h322 ha' φ' w).symm.trans (Eq.trans ?_ (p1bx24_u In h322 ha φ w))
    exact (f.symm.comm (φ'.symm.φ w)).symm
  have hD : ∀ z, μ (t4kM (p1bvTa In h322 j x) (p1Mob e z)) = t4kM (p1bvTa In h322 j' y) z :=
    fun z => by
      obtain ⟨w, rfl⟩ : ∃ w, p1bvTΘ In h322 j' y w = z :=
        ⟨(p1bvTΘ In h322 j' y).symm z, (p1bvTΘ In h322 j' y).apply_symm_apply z⟩
      rw [hTh w]
      exact congrArg My (Mx.symm_apply_apply w)
  refine p1bx24_into TF In h322 (hrT j') ha' φ' (e₁.trans (e₀.trans hζ)) ⟨?_, ?_⟩
  · have hol1 : P1BvgHol Mx := p1bvtMh_holo (p1bvg_hol_T In h322 ha)
    have hol2 : P1BvgHol My := p1bvtMh_holo (p1bvg_hol_T In h322 ha')
    have hol : P1BvgHol μ := p1bv_holo_trans hol1.symm hol2
    refine fun q => zy_anti_pull jStd _ μ.symm hol.symm ?_
    have h := hz (μ.symm q)
    rw [← hu, μ.apply_symm_apply] at h
    exact h
  · rw [hv']
    exact p1bx23_ne p1bwT_hs0 hΛ hΛ' ((norm_le_pi_norm _ p1nbJ).trans_lt
      (p1bwT_mem In h322 j' y).1) μ hD hu H hz hr

end Geo

end GWMemoir
