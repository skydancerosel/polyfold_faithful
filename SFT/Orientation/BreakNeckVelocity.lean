import SFT.Orientation.BreakRelated
import SFT.Orientation.GluedSectionDeriv

/-!
# The derivative of the glued map on the necks at a point near a building with several floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2, Lectures 11.1, 11.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), Theorem 3.13 and Appendix 5.11.

Let `X` be a chart centred at a building with one floor and without nodes, and `Φ₀` an isomorphism from its centre to the member `Ψ'(p₀')` of a second chart `X'` with `r_l(p₀') ≠ 0`. Let `p_t` be a curve in `X` through the centre, whose image under the transition is a curve in `X'` for which the domain of the glued map does not change. Then the derivative of the glued maps of `X'` along
the curve is a field `Ẇ` on the glued surface, also on the necks, and it is compared here with the derivative of the maps of `X`.

* `frM_self`: the maps between the surfaces of a family are the identity if the parameter is the same.
* **`Change.eventually_value_fix`**: the values of the maps along the transition at all points of the glued surface off the punctures, for the points `p` whose image has the domain of `p₀'`.
* **`Change.exists_velocity_fix`**: there are the velocity `η` of the isomorphisms and one number `r` such that at all points off the punctures `Ẇ = DΘ (ξ + T(a,u) η) + r ∂_a`, `ξ` the derivative of the maps of `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open SmallDiskStructure FrozenBase LocalFamily

section Lift

variable {L : Type} {α : MarkedSurface L} {α' : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily α'}

/-- **The map from the surface with the parameter `o₀` to the surface with the parameter `o`** is the identity for `o = o₀`. -/
theorem frM_self {o₀ o : F.O} (h : o = o₀) {p : α.X.S} (hp : p ∈ F.𝒟.dom (F.c .exponential o₀)) : frM o₀ o (F.𝒟.proj (F.c .exponential o₀) p) = F.𝒟.proj (F.c .exponential o) p := by
  have key : ∀ o : F.O, o = shift (F.frozenZero o₀) → frM o₀ o (F.𝒟.proj (F.c .exponential o₀) p) = F.𝒟.proj (F.c .exponential o) p := by
    rintro _ rfl; exact frozenMap_zero (short_exponential F) o₀ hp
  exact key _ (h.trans (LocalFamily.shift_zero o₀).symm)

variable {o₀ : F.O} {o₀' : F'.O} {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}
  (g : PtGerm χ y) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {O : W → F.O} {q : W → α'.marks → α.X.S} {ν : W → F.Npar o₀ × F.𝔡.E} {ν' : W → F'.Npar o₀' × F'.𝔡.E}
  (h : NeckAlong o₀ O ν) (hq : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => q w i) 0) (hq0 : q 0 = y) (h' : NeckAlong o₀' (fun w => g.μ (movT O q w)) ν')

include h hq hq0 h' in
/-- **The maps `movedBack` give the inverse isomorphisms of the germ, at all points of the glued surface**, for the parameters `w` for which the image has the parameter `o₀'`. -/
theorem eventually_inv_movedBack_fix [IsEmpty α.X.nodes] [Finite α'.marks] (h0 : o₀ = 0) (hy : IsStartPt χ y) : ∀ᶠ w in 𝓝 (0 : W), g.μ (movT O q w) = o₀' → ∀ s ∈ F'.𝒟.dom (F'.c .exponential o₀'),
    g.inv (movT O q w) (F'.𝒟.proj (F'.c .exponential (g.μ (movT O q w))) s) = F.𝒟.proj (F.c .exponential (O w)) ((surfZero h0).φ (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s))) := by
  have hd : ∀ (p : α.X.S) x, p ∉ F.𝒟.cdisk x 1 := fun p x => isEmptyElim (nodeOf x)
  obtain ⟨k1, -, -⟩ := movedMap_spec g h hq hq0 h' hy fun i x => hd _ x
  obtain ⟨b1, -⟩ := movedBack_spec g h hq hq0 h' hy fun i x => hd _ x
  filter_upwards [k1, b1, h.exists_iso, (tendsto_movT h hq hq0).eventually g.smooth] with w ⟨_, a1⟩ ⟨_, a2⟩ ⟨_, a3⟩ a5 hw s hs
  obtain ⟨p, -, hp⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential o₀)) (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s))
  have e1 := a1 (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s))
  rw [a2, frM_self hw hs] at e1
  have e2 : frM o₀ (O w) (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s)) = F.𝒟.proj (F.c .exponential (O w)) p := (congrArg (frM o₀ (O w)) hp.symm).trans (a3 p (hd p))
  have e3 : (surfZero h0).φ (movedBack g O q w (F'.𝒟.proj (F'.c .exponential o₀') s)) = p := (congrArg (surfZero h0).φ hp.symm).trans (surfZero_proj h0 p)
  rw [e3, ← e2]
  exact (congrArg (g.inv (movT O q w)) e1).trans ((PtGerm.inv_apply g a5).1 _)

end Lift

end SFT.Orientation

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Filler SFT.Orientation LocalFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype fintypeFreeX

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)
  (hN : (NodedSurface.sigma X.Y).nodalPts = ∅)

/-! ## 1. The values of the glued maps -/

/-- The point `x` is in the part of `X'` which is mapped to the glued surface of `p₀'`. -/
theorem mem_dom_of_multi {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O) {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) : x.2 ∈ (X'.𝓕.S.G x.1).𝒟.dom (X'.𝓕.T.plumb (X'.𝓕.parO p₀') x.1) :=
  (mem_dom_iff_member (.of_mem (mem_glueDom hp')) (goodAt hp').param).1 hx

/-- **The parameter of the image is the one of `p₀'`**, if the family has the same parameter. -/
theorem eventually_μ_eq : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → X'.𝓕.famPar (C.f p) = X'.𝓕.famPar p₀' → ∀ c : X.I, (C.D.g c).μ (tauB C.D X'.K (C.parAt p) c) = X'.𝓕.parO p₀' (C.D.e c) := by
  filter_upwards [C.eventually_famPar] with p a hp he c
  have e1 := congrFun ((a hp).symm.trans he) (C.D.e c)
  rw [C.newPar_apply] at e1
  exact Subtype.ext (e1.trans (optO_val _ ((goodAt hp').param (C.D.e c))).symm)

include hN in
/-- The value of the map of `Ψ(p)` at the moved point, at all points of the glued surface. -/
theorem eventually_oldVal_fix (hT : X.B.top = 0) {c : X.I} {q : (X'.Y (C.D.e c)).S} (hx : (⟨C.D.e c, q⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) {y₀ : (X.Y c).S} (hy : C.glIso.φ ⟨c, y₀⟩ = toGl X' p₀' ⟨C.D.e c, q⟩) (hyp : (⟨c, y₀⟩ : X.Srf.S) ∉ X.B.punct) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → X'.𝓕.famPar (C.f p) = X'.𝓕.famPar p₀' → C.M.oldVal p c q = uOf p (C.bkB (C.parAt p - C.b₀) ⟨c, y₀⟩) := by
  have hem := isEmpty_nodesB hN c
  have : Finite (markedPieces X'.B X'.P (C.D.e c)).marks := (X'.𝓕.T.isUniformizing (C.D.e c)).adm.finite
  have hG : IsOpen (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between (isCompact_singleton (x := (⟨c, y₀⟩ : X.Srf.S))) hG (by rintro _ rfl; rw [hN, union_empty]; exact hyp)
  have h1 := (C.tendsto_bkB hN ⟨c, y₀⟩).2.comp C.tendsto_subB
  have h2 := C.tendsto_subB.eventually (eventually_inv_movedBack_fix (C.D.g c) (C.neckAlong_nuB hN c) (C.contMDiffAt_qB c) (C.qB_zero c) (C.neckAlong_nuB' hN c) (parO_centerB X c) (C.D.start c))
  have h1' : (C.pcIso c).φ y₀ = _ := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) hy
  filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 (k2 rfl)), h2, visible_center (X := X) ⟨k1, k3⟩, C.eventually_iso, C.eventually_μ_eq] with p a1 a2 a3 a4 a5 hp he
  obtain ⟨b1, b2, -⟩ := a4 hp
  have hμ : ∀ b : C.Par, b = C.parAt p → (C.D.g c).μ (tauB C.D X'.K b c) = X'.𝓕.parO p₀' (C.D.e c) := by rintro _ rfl; exact a5 hp he c
  have e1 := a2 (hμ (C.b₀ + (C.parAt p - C.b₀)) (add_sub_cancel _ _)) q (mem_dom_of_multi hp' hx)
  have e2 : ∀ b : C.Par, b = C.parAt p → ∀ y : (X.Y c).S, (C.D.g c).inv (tauB C.D X'.K b c) ((X'.𝓕.S.G (C.D.e c)).𝒟.proj ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (tauB C.D X'.K b c))) q) = (X.𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (tauB C.D X'.K b c).1) y →
      C.M.oldVal p c q = repVal X.𝓕.𝔅 X.L X.β p.1 ⟨c, y⟩ := by
    rintro _ rfl y h
    exact C.M.oldVal_eq X.hβ b2 (mem_dom_of_not_mem fun z => isEmptyElim (nodeOf z)) h
  have e3 := e2 (C.b₀ + (C.parAt p - C.b₀)) (add_sub_cancel _ _) _ e1
  rw [← h1'] at e3
  refine e3.trans (((a3 hp _ a1).2).trans ?_)
  have e4 : ∀ j : Fin (X.B.top + 1), gluedShift p.1.1 j = 0 := fun j => by
    obtain rfl : j = 0 := Fin.ext (by have := j.2; change (j : ℕ) = 0; omega)
    exact gluedShift_zero
  rw [e4]
  exact Prod.ext (add_zero _) rfl

include hN in
/-- **The values of the maps along the transition, also on the necks.** Let `y` be the point of the centre which corresponds to the point `[x]` of the glued surface of `p₀'`. Then for all `p` near the centre for which the glued surface of `f(p)` is the one of `p₀'` the glued map of `Ψ'(f(p))` at `x` is `(-d) ∗ Θ(ũ_p(y_p))`, with the moved points `y_p` and one number `d` for all points `x`. -/
theorem eventually_value_fix (hr : ∀ l, p₀'.1.1 l ≠ 0) (hT : X.B.top = 0) {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (hxp : x ∉ X'.B.punct) {y : X.Srf.S} (hy : C.glIso.φ y = toGl X' p₀' x) (hyp : y ∉ X.B.punct) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → X'.𝓕.famPar (C.f p) = X'.𝓕.famPar p₀' → gluePar (C.f p).1 = gluePar p₀'.1 → glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (C.f p)) (C.f p).1 x =
        ((uOf p (C.bkB (C.parAt p - C.b₀) y)).1 - C.M.lev X'.lam p 0, C.Θ (uOf p (C.bkB (C.parAt p - C.b₀) y)).2) := by
  obtain ⟨c', q⟩ := x
  obtain ⟨c, y₀⟩ := y
  obtain rfl : C.D.e c = c' := congrArg Sigma.fst hy
  filter_upwards [C.eventually_oldVal_fix hN hT hx hy hyp, C.eventually_iso, C.eventually_r_ne hr] with p a1 a2 a3 hp he hg
  obtain ⟨b1, b2, hq, -⟩ := a2 hp
  have hr' := r_nonneg hp
  have h1 := C.tr.val_eq p b1 hr' c q (by rw [hg]; exact hx) hxp
  have h2 := C.T.newVal_shift (C.tr.sub b1) hr' c q
  have h3 : floorBottom (C.M.newR X'.lam p) (flo X'.hB ⟨C.D.e c, q⟩) = 0 := floorBottom_eq_zero_of_ne (fun l => by rw [← C.tr.r_eq p b1 hr']; exact a3 hp l) _
  rw [h3, a1 hp he] at h2
  rw [h1]
  exact Prod.ext ((congrArg Prod.fst h2).trans (sub_eq_add_neg _ _).symm) (congrArg (fun z => C.Θ z.2) h2)

/-! ## 2. The derivative -/

/-- **The derivative of the glued maps along a curve with fixed domain** is `Ẇ`, in the coordinates of the embedding. -/
theorem hasDerivAt_glueAt {c : ℝ → X'.Sp 0} {w : (ZSp δ X'.hB X'.N) 0} (hc : FixCurve X' c w) (h0 : c 0 = p₀') {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (hxp : x ∉ (endSystem δ X'.hB).pts) :
    HasDerivAt (fun t => glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (c t)) (c t).1 x) (cvT X'.N (gVel X' p₀' w (ChartData.pr p₀' x))) 0 := by
  subst h0
  have h1 := (cvT X'.N : (ℝ × (Fin X'.N → ℝ)) →L[ℝ] ℝ × RN X'.N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.vder_glW hxp hx).val
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ((cvT X'.N).apply_symm_apply _).symm)

/-- The parameters of the family are fixed along such a curve. -/
theorem famPar_fix {c : ℝ → X'.Sp 0} {w : (ZSp δ X'.hB X'.N) 0} (hc : FixCurve X' c w) (h0 : c 0 = p₀') : ∀ᶠ t in 𝓝 (0 : ℝ), X'.𝓕.famPar (c t) = X'.𝓕.famPar p₀' ∧ gluePar (c t).1 = gluePar p₀'.1 := by
  subst h0
  filter_upwards [hc.gl, hc.v] with t a b
  constructor
  · funext c'
    exact Prod.ext (funext fun e => congrFun a _) (congrFun b c')
  · funext c'
    refine Subtype.ext (funext fun e => ?_)
    change (if ‖glPar (c t).1 _‖ < 1 then gluingConst (glPar (c t).1 _) else 0) = _
    rw [a]; rfl

/-- **The variation of the glued surface is `0`** in the direction of a curve with fixed domain. -/
theorem glPar_fix (hp' : p₀' ∈ X'.O) {c : ℝ → X'.Sp 0} {w : (ZSp δ X'.hB X'.N) 0} (hc : FixCurve X' c w) (h0 : c 0 = p₀') {w' : X'.Sp 0} (hf : HasDerivAt c w' 0) : X'.glPar p₀' w' = 0 := by
  funext c'
  have k2 : HasDerivAt (fun t => famLog X'.𝓕 p₀' (c t) c') (fderiv ℝ (fun p : X'.Sp 0 => famLog X'.𝓕 p₀' p c') p₀' w') 0 :=
    (differentiableAt_famLog hp' c').hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf h0.symm
  refine k2.unique ((hasDerivAt_const (0 : ℝ) (famLog X'.𝓕 p₀' p₀' c')).congr_of_eventuallyEq ?_)
  filter_upwards [famPar_fix hc h0] with t a
  exact congrArg (parLog (X'.𝓕.parO p₀' c')) (congrFun a.1 c')

include hN in
/-- **The derivative of the transition at a point near a building with several floors, at all points of the glued surface**, for a curve whose image has a fixed domain. -/
theorem exists_velocity_fix [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, p₀'.1.1 l ≠ 0) (hT : X.B.top = 0) {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O) {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0) {w : (ZSp δ X'.hB X'.N) 0} (hc : FixCurve X' (fun t => C.f (X.Sp.toBase 1 (q t))) w) :
    ∃ (r : ℝ) (η : X.Srf.S → E2), SmoothVectorField η ∧ (∀ x ∈ X.B.special, η x = 0) ∧
      IsDbar X.Srf.j η ((Complex.I / 2) • (X.𝓕.domainVar.A (X.Sp.toBase 1 q').2 - C.glVar.A 0)).val ∧
      ∀ x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1), x ∉ (endSystem δ X'.hB).pts → ∀ y ∉ X.B.punct, C.glIso.φ y = toGl X' p₀' x →
        cvT X'.N (gVel X' p₀' w (ChartData.pr p₀' x)) = ((velVal X (X.Sp.toBase 1 q') η y).1 + r, fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (velVal X (X.Sp.toBase 1 q') η y).2) := by
  let p : ℝ → X.Sp 0 := fun t => X.Sp.toBase 1 (q t)
  have hp : HasDerivAt p (X.Sp.toBase 1 q') 0 := (X.Sp.toBase 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
  have hp0 : p 0 = X.center := h0
  have hf0 : C.f (p 0) = p₀' := by rw [hp0, C.f_center]
  have hpt : Tendsto p (𝓝 0) (𝓝 X.center) := hp0 ▸ hp.continuousAt.tendsto
  obtain ⟨b', hb, hv⟩ := C.exists_hasDerivAt_parAtB hN h0 hq
  let θ : ℝ → C.Par := fun t => C.parAt (p t) - C.b₀
  have hθ : HasDerivAt θ b' 0 := hb.sub_const C.b₀
  have hθ0 : θ 0 = 0 := by change C.parAt (p 0) - C.b₀ = 0; rw [hp0, C.parAt_center, sub_self]
  obtain ⟨η, k1, k2, k3, k4⟩ := C.exists_velocityB hN hθ hθ0 hv (C.fderiv_nuB'_eq hN h0 hq hm hf hb)
  rw [glPar_fix hp' hc hf0 hf] at k3
  refine ⟨-deriv (fun t => C.M.lev X'.lam (p t) 0) 0, η, k1, k2, k3, fun x hx hxp y hyp hy => ?_⟩
  have hG : HasDerivAt (fun t => uOf (p t) (C.bkB (θ t) y)) (velVal X (X.Sp.toBase 1 q') η y) 0 := by
    have h1 := hasDerivAt_move (F := fun z : ℝ × (NodedSurface.sigma X.Y).S => uOf (p z.1) z.2) (x := y) (mdifferentiableAt_uOf hq (by rw [hN, union_empty]; exact hyp)) (k4 y).1 (by rw [hθ0]; exact (C.tendsto_bkB hN y).1) (hasDerivAt_uOf hp0 hp hyp)
    have h2 : (fun y => uOf (p 0) y) = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ := by rw [hp0]; rfl
    rw [h2, (k4 y).2] at h1
    exact h1
  have hL := hasDerivAt_glueAt hc hf0 hx hxp
  set A := cvT X'.N (gVel X' p₀' w (ChartData.pr p₀' x)) with hA
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (C.f (p t))) (C.f (p t)).1 x = ((uOf (p t) (C.bkB (θ t) y)).1 - C.M.lev X'.lam (p t) 0, C.Θ (uOf (p t) (C.bkB (θ t) y)).2) := by
    filter_upwards [hpt.eventually (C.eventually_value_fix hN hr hT hx (fun h => hxp ((mem_pts_iff X'.hB).2 (Or.inl h))) hy hyp), hm, famPar_fix hc hf0] with t a b c using a b c.1 c.2
  have g1 : HasDerivAt (fun t => (uOf (p t) (C.bkB (θ t) y)).1) (velVal X (X.Sp.toBase 1 q') η y).1 0 := (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG
  have g2 : HasDerivAt (fun t => (uOf (p t) (C.bkB (θ t) y)).2) (velVal X (X.Sp.toBase 1 q') η y).2 0 := (ContinuousLinearMap.snd ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hG
  have l1 := (ContinuousLinearMap.fst ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
  have l2 := (ContinuousLinearMap.snd ℝ ℝ (RN X'.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
  have m1 : HasDerivAt (fun t => C.M.lev X'.lam (p t) 0) ((velVal X (X.Sp.toBase 1 q') η y).1 - A.1) 0 := by
    refine (g1.sub l1).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
    change _ = _ - (glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (C.f (p t))) (C.f (p t)).1 x).1
    rw [ht]; ring
  have m2 : HasDerivAt (fun t => C.Θ (uOf (p t) (C.bkB (θ t) y)).2) (fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (velVal X (X.Sp.toBase 1 q') η y).2) 0 := by
    refine ((C.smooth_Θ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) g2 ?_
    rw [hθ0, (C.tendsto_bkB hN y).1, hp0]; rfl
  refine Prod.ext ?_ (l2.unique (m2.congr_of_eventuallyEq (hev.mono fun t ht => congrArg Prod.snd ht)))
  change A.1 = _ + -deriv _ 0
  rw [m1.deriv]; ring

end SFT.Perturbation.Change
