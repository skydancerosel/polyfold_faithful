import GWMemoir.P1GlGl37

/-!
# The chart at `D₁₂₃` into the model at a smooth centre: the forward half on the chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl37`.

## The glued point is the map of the object

At a point `q = (λ, a, η)` of a chart `T_j` at `D₁₂₃` of the family with `a ≠ 0`, the object is
`(S², W_T(a, κ)) → S²`, `u_x` (`p1nstU`, `x` the point of the ghost-bubble set of the tree chart,
`κ = κ₀ + λ`), and its domain is identified with `sphere3` by `M_{W_T}⁻¹` (`p1nstDomIso`).
**`p1g38_Tx_eq`**: `T_q(y) = u_x(M_{W_T}(y))`, from `M_{c(a)}⁻¹ ∘ M_{W_T} = Θ_T(a, κ)`
(`p1tst_theta_th`) and the closed form of the glued map (`p1ns_gl_eq_retr`).

* `p1g38_rep_sph`: a stable map on a marked sphere `(S², w)` with map `U` is represented at a
  smooth centre `C` at every `z` whose blocks represent the continuous section `ex_{u_C}⁻¹ ∘ T`,
  where `T = U ∘ M_W` lies in the hemispheres of `u_C`;
* **`p1g38_rep_T`**: the object of `T_j` at `q`, `a ≠ 0`, is represented at `C` at every `z`
  whose blocks represent `ex_{u_C}⁻¹ ∘ T_q`.

## The centre and the forward half

* **`p1g38_exists_centre`**: at a glued point a smooth `u` with `T_q(y)` in the hemisphere of
  `u(y)` for every `y` (`p1g6_exists_smooth_hemi`) and an atlas `As` of `sphere3` at `u = id`
  whose discs lie in the charts for `u` (`exists_atlas_two`);
* **`p1g38_fwd_T`**: for a point `q₀` of `T_j` with `a ≠ 0` and a centre `p1g14C u As` as above,
  a radius `R`, an open `W ∋ q₀` and a map `τ₀` into the ball model of radius `R` at the centre,
  sc-smooth on `W`, with `p1ggcRep C R (Ψ(q)) (τ₀ q)` for every `q ∈ W`;
* **`p1g38_fwd_T_exists`**: the same with the centre chosen at `q₀`.

This is the forward half of a local chart of `T_j` at `q₀` into the model at the centre
(`P1ggLocChart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The representation on a marked sphere -/

section Sph

variable {d : ℝ}

/-- **A stable map on a marked sphere `(S², w)` with map `U` is represented at a smooth centre
`C`** at every `z` whose blocks represent the continuous section `ex_{u_C}⁻¹ ∘ T`, where
`T = U ∘ M_W`, `W` the triple `w`, lies in the hemispheres of `u_C`. -/
theorem p1g38_rep_sph {α : StableMap omS2 3 3 d} {w : Fin 3 → S2} {hw : Injective w}
    (hd : α.dom = p1nmSph w hw) {U : S2 → S2} (hu : HEq α.u U) (W : p1Conf3)
    (hW : ∀ i, p1Pt W i = w i) {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R} {T : S2 → S2}
    (hT : ∀ y, T y = U (p1Mob W y)) (hh : ∀ y, T y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u T))
    (hr : IsRep (p1g6Eta C.u T) (C.blk z)) : p1ggcRep C R α z := by
  obtain ⟨dom, u, _, _, _, _, _, _⟩ := α
  dsimp only at hd hu
  subst hd
  have e := eq_of_heq hu
  subst e
  refine ⟨⟨_, hc, hr⟩, p1nstDomIso (w := w) _ hW, fun η hc' hr' x' => ?_⟩
  have e : η = p1g6Eta C.u T :=
    p1n_rep_unique C.δ C.h0 C.hmono C.hu.continuous C.A hc' hr' hc hr
  rw [e]
  refine (p1g6_ex_eta hh _).trans ?_
  change T (p1MobInv W x') = _
  rw [hT]
  exact congrArg u (p1Mob_p1MobInv W x')

end Sph

/-! ## 2. The charts at `D₁₂₃` of the family -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The point of the ghost-bubble set of the tree chart of a point of `T_j`. -/
abbrev p1g38X (j : Fin nT) (q : (p1g2Psi D (.T j)).O) :=
  p1off2Pt D.CT D.hle isCutoff_stdCutoff q.down

/-- The glued point `T_q` of a point of `T_j`. -/
abbrev p1g38Tx (j : Fin nT) (q : (p1g2Psi D (.T j)).O) : S2 → S2 :=
  p1g36Tx D.CT D.hle (D.lT j) (D.κT j) (D.cT j) q.down.1

lemma p1g38_lam (j : Fin nT) (q : (p1g2Psi D (.T j)).O) :
    P1TripLam (D.lT j) (D.κT j + q.down.1.1.1) :=
  p1tuLam (D.hΛT j) (p1t1In q.down)

lemma p1g38_mem_t4kΛ (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) :
    q.down.1.1.2 p1nbJ ∈ t4kΛ :=
  ⟨ha0, p1to_half (p1g38X D j q)⟩

/-- **The glued point is the map of the object read on `sphere3`**: at `q`, `a ≠ 0`,
`T_q(y) = u_x(M_{W_T}(y))`. -/
theorem p1g38_Tx_eq (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) (y : S2) :
    p1g38Tx D j q y = p1nstU (D.cT j) stdCutoff (p1g38X D j q)
      (p1Mob (p1tstWx (p1g38_lam D j q) (p1g38X D j q) ha0) y) := by
  have hΛ : (p1g38X D j q).1.1 ∈ t4kΛ := p1g38_mem_t4kΛ D j q ha0
  set x := p1g38X D j q
  set η := p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) x.1.2
  set θ := p1tsTh (D.lT j) x.1.1 (D.κT j + q.down.1.1.1) y with hθ
  have e1 : p1nstU (D.cT j) stdCutoff x (p1Mob (p1tstWx (p1g38_lam D j q) x ha0) y) =
      p1Mob (D.cT j) (p1NGl stdCutoff x.1.1 (p1NPre p1NLoc η)
        (nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1tstWx (p1g38_lam D j q) x ha0) y))) := rfl
  rw [e1, p1tst_theta_th ha0 (p1to_half x) (p1g38_lam D j q) y,
    p1ns_gl_eq_retr isCutoff_stdCutoff hΛ η (ζ := p1nsZeta p1nsChit η)
      (fun y hy => p1nsZeta_neck _ hy) (fun z => rfl) θ (A := p1nsAf η θ)
      (fun hy => p1nsAf_far _ hy)]
  change p1Mob (D.cT j) (retr (p1nsKE stdCutoff x.1.1
    (p1tsThf (D.lT j) (x.1.1, D.κT j + q.down.1.1.1, y)) (p1nsAf η θ)
    (nodeSec_G stdCutoff x.1.1 (p1nsZeta p1nsChit η) θ))) = _
  rw [← p1tsTh_eq_f (D.lT j) hΛ]

/-- **The object of `T_j` at `q`, `a ≠ 0`, is represented at a centre `C` at every `z` whose
blocks represent the continuous section `ex_{u_C}⁻¹ ∘ T_q`.** -/
theorem p1g38_rep_T (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0)
    {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R} (hh : ∀ y, p1g38Tx D j q y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1g38Tx D j q)))
    (hr : IsRep (p1g6Eta C.u (p1g38Tx D j q)) (C.blk z)) :
    p1ggcRep C R ((p1g2Psi D (.T j)).obj q).1 z :=
  p1g38_rep_sph ((p1TripObjF_dom_ne (p1g38_lam D j q) (D.hRT j) (p1g38X D j q) ha0).trans
      (p1TripDomSaF_eq_sph _ _ (p1g38_lam D j q)))
    (p1TripObj_ne_dom_u (p1g38_lam D j q) (D.hRT j) (p1g38X D j q) ha0).2 _
    (p1Pt_p1tstW ha0 (p1to_half (p1g38X D j q)) (p1g38_lam D j q))
    (p1g38_Tx_eq D j q ha0) hh hc hr

/-- **A centre at a glued point of `T_j`**: a smooth `u` with `T_q(y)` in the hemisphere of
`u(y)` for every `y`, and an atlas of `sphere3` at `u = id` whose discs lie in the charts for
`id` and `u`. -/
theorem p1g38_exists_centre (j : Fin nT) (q : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q ≠ 0) :
    ∃ (u : sphere3.S → S2) (_ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
      (As : SectionAtlas (E := E2) sphere3 ncMU), DiscsInCharts As ∧ DiscsInChartsAt u As ∧
        ∀ y, p1g38Tx D j q y ∈ ncM_hemi (u y) := by
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g36_continuous_Tx D.CT D.hle (D.lT j)
    (D.κT j) (D.cT j) (p1g38_mem_t4kΛ D j q ha0) (p1g38_lam D j q))
  obtain ⟨As, hAs, hDu⟩ := exists_atlas_two contMDiff_ncMU.continuous hu.continuous
  exact ⟨u, hu, As, hAs, hDu, hh⟩

/-- The domain `ppDom` of the parameters `(a, η)` of the chart `T_j`. -/
abbrev p1g38U₀ (j : Fin nT) : Set ((parDom (Fin sphTree2.k → ℂ) (ntEuSc D.CT)) 0) :=
  ppDom (Fin sphTree2.k → ℂ) (ntEuSc D.CT) (D.ρT j) {x | ‖x‖ < D.rT j}

lemma isOpen_p1g38U₀ (j : Fin nT) : IsOpen (p1g38U₀ D j) :=
  isOpen_ppDom (isOpen_lt continuous_norm continuous_const)

lemma p1g38_mem_trcDom (j : Fin nT) (q : (p1g2Psi D (.T j)).O) :
    q.down.1 ∈ p1trcDom (D.ΛT j) (D.κT j) (p1g38U₀ D j) :=
  p1t1O_sub_cr D.CT isCutoff_stdCutoff le_rfl le_rfl q.down.2

/-- **The forward half of a local chart of `T_j` into the model at a centre**: at a point `q₀`
with `a ≠ 0` and a centre `p1g14C u As` with `T_{q₀}(y)` in the hemisphere of `u(y)` for every
`y`, a radius `R`, an open `W ∋ q₀` and a map `τ₀` into the ball model, sc-smooth on `W`, with
`Ψ(q)` represented at `τ₀ q` for `q ∈ W`. -/
theorem p1g38_fwd_T (j : Fin nT) (q₀ : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q₀ ≠ 0)
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
    (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')
    (hh₀ : ∀ y, p1g38Tx D j q₀ y ∈ ncM_hemi (u y)) :
    ∃ (R : ℝ) (hR : 0 < R) (W : Set (p1g2Psi D (.T j)).O)
      (τ₀ : (p1g2Psi D (.T j)).O → p1ggcO (p1g14C hu As hDu δ' h0' hmono').W R),
      IsOpen W ∧ q₀ ∈ W ∧
      (p1g2Psi D (.T j)).P.IsScSmoothOn (p1ggcPoly (p1g14C hu As hDu δ' h0' hmono').W hR)
        τ₀ W ∧
      ∀ q ∈ W, p1ggcRep (p1g14C hu As hDu δ' h0' hmono') R ((p1g2Psi D (.T j)).obj q).1
        (τ₀ q) := by
  set C := p1g14C hu As hDu δ' h0' hmono' with hCdef
  obtain ⟨B, F, U, hBo, hBΛ, hFs, hUo, hx₀U, hUB, hU⟩ :=
    p1g37_fwd_raw D.CT D.hle D.hT1 (D.lT j) (D.κT j) (D.cT j) (D.hΛo j) (D.hΛT j)
      (isOpen_p1g38U₀ D j) hu hDu δ' h0' hmono' (p1g38_mem_trcDom D j q₀)
      (p1g38_mem_t4kΛ D j q₀ ha0) hh₀
  have hd := isScDomain_p1tsXDom D.CT (D.hΛo j) (D.κT j) (isOpen_p1g38U₀ D j) hBo
  have hFc : ContinuousOn F (p1tsXDom D.CT (D.ΛT j) (D.κT j) (p1g38U₀ D j) B) :=
    (hFs 0).continuousOn_base
  set R := ‖F q₀.down.1‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  have hπ : Continuous fun q : (p1g2Psi D (.T j)).O =>
      (q.down.1 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set W : Set (p1g2Psi D (.T j)).O := {q | q.down.1 ∈ U ∧ ‖F q.down.1‖ < R} with hWdef
  have hWo : IsOpen W := by
    have h1 : IsOpen (U ∩ F ⁻¹' ball 0 R) := (hFc.mono hUB).isOpen_inter_preimage hUo isOpen_ball
    have e : W = (fun q : (p1g2Psi D (.T j)).O => q.down.1) ⁻¹' (U ∩ F ⁻¹' ball 0 R) := by
      ext q
      simp only [hWdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_ball, dist_zero_right]
    rw [e]
    exact h1.preimage hπ
  set τ₀ : (p1g2Psi D (.T j)).O → p1ggcO C.W R := fun q =>
    if hq : ‖F q.down.1‖ < R then ULift.up ⟨F q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hR⟩ with hτ₀def
  have hτ : ∀ q ∈ W, (τ₀ q).down.1 = F q.down.1 := fun q hq => by
    simp only [hτ₀def, dif_pos hq.2]
  refine ⟨R, hR, W, τ₀, hWo, ⟨hx₀U, by rw [hRdef]; linarith⟩, ?_, fun q hq => ?_⟩
  · exact saC_isScSmoothOn_retract _ _ _ _ hWo hd hFs (fun q hq => hUB hq.1) hτ
  · obtain ⟨hh, hc, hr⟩ := hU _ hq.1
    have ha : p1g2A D j q ≠ 0 := (hBΛ (hUB hq.1).2).1.1
    have hb : C.blk (τ₀ q) = (F q.down.1).1 := by
      change (τ₀ q).down.1.1 = _
      rw [hτ q hq]
    have hr' : IsRep (p1g6Eta C.u (p1g38Tx D j q)) (C.blk (τ₀ q)) := by
      rw [hb]; exact hr
    exact p1g38_rep_T D j q ha hh hc hr'

/-- **The forward half at a glued point of `T_j`, with the centre chosen there.** -/
theorem p1g38_fwd_T_exists (j : Fin nT) (q₀ : (p1g2Psi D (.T j)).O) (ha0 : p1g2A D j q₀ ≠ 0)
    (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ') :
    ∃ (C : P1ggCentre) (R : ℝ) (hR : 0 < R) (W : Set (p1g2Psi D (.T j)).O)
      (τ₀ : (p1g2Psi D (.T j)).O → p1ggcO C.W R), C.δ = δ' ∧ IsOpen W ∧ q₀ ∈ W ∧
      (p1g2Psi D (.T j)).P.IsScSmoothOn (p1ggcPoly C.W hR) τ₀ W ∧
      ∀ q ∈ W, p1ggcRep C R ((p1g2Psi D (.T j)).obj q).1 (τ₀ q) := by
  obtain ⟨u, hu, As, -, hDu, hh⟩ := p1g38_exists_centre D j q₀ ha0
  obtain ⟨R, hR, W, τ₀, hWo, hq₀, hs, hr⟩ := p1g38_fwd_T D j q₀ ha0 hu hDu δ' h0' hmono' hh
  exact ⟨_, R, hR, W, τ₀, rfl, hWo, hq₀, hs, hr⟩

end Glob

end GWMemoir
