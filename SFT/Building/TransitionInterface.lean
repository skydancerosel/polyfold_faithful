import SFT.Building.TransitionNodes
import SFT.Building.TransitionIface
import SFT.Building.TransitionAngles

/-!
# The transition between two charts: the interfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1 (Steps 3, 4) and 12.2.

* `BaseLoops.withEmb`, `ifaceOrb_congr`: the loops of the second building with the embedding of the first one; at interfaces with the same periodic orbit the weighted orbits are equal, and the
  parametrizations of the loops differ by a rotation.
* `repVal_iface_low`, `repVal_iface_up`: the values of the glued map on the discs of an interface pair.
* **`Heights.exists_isNewIface`**: at an interface `j` of the second building with `r'_j(p₀') = 0`, the new map `(-lev_j) ∗ w_p ∘ φ_p⁻¹` on the two discs has the form `IsNewIface`: it is
  given by the old coordinates `(r, c^x, c^y, m, ϑ, h)`, the normal form of `φ_p⁻¹` on the neck and the shifts `σ_{l,j}`, `σ_{l+1,j+1}`.
* `Heights.newVal_rev`: at identified points of a neck the new map has the same value, up to the shift of the floors.
* **`Heights.exists_ifaceCoord`**: the sc-smooth coordinates of the new map at every interface of the second building, for `r'_j(p₀') = 0` and for `r'_j(p₀') > 0`; in the first case the angles correspond
  under `φ_p⁻¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

/-! ## 0. The orbits of the two buildings -/

/-- **The loops of the second building, with the embedding of the first one.** -/
def BaseLoops.withEmb (L' : BaseLoops B' N') (L : BaseLoops B N) : BaseLoops B' N := { L' with emb := L.emb, smooth := L.smooth, embedding := L.embedding, immersion := L.immersion }

/-- If corresponding interfaces have the same orbit, the weighted orbits in `ℝᴺ` are equal, and the parametrizations differ by a rotation. -/
theorem ifaceOrb_congr {L : BaseLoops B N} {L₁ : BaseLoops B' N} (hL : L₁.emb = L.emb) (z : IfacePair B) (z' : IfacePair B') (h : B'.orbit z'.1.1 = B.orbit z.1.1) :
    ifaceOrb δ L₁ hB' z' = ifaceOrb δ L hB z ∧ ∃ m : ℝ, ∀ t : ℝ, loopR (L.emb ∘ L.γ z.1.1) t = loopR (L₁.emb ∘ L₁.γ z'.1.1) (t + m) := by
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 fun h0 => (hB.orbit_none _).1 h0 (iface_punct z).1
  obtain ⟨γ, h1, h2⟩ := L.mem _ _ hP
  obtain ⟨γ', h1', h2'⟩ := L₁.mem _ _ (h.trans hP)
  obtain ⟨c, hc⟩ := (P.1.mem_reps_iff h1').1 h1
  have e1 : L.emb ∘ L.γ z.1.1 = shiftLoop (L₁.emb ∘ L₁.γ z'.1.1) c := funext fun t => by
    rw [shiftLoop_apply, comp_apply, comp_apply, h2, h2', hL, hc]
  have e2 : range (shiftLoop (L₁.emb ∘ L₁.γ z'.1.1)) = range (shiftLoop (L.emb ∘ L.γ z.1.1)) := by
    rw [e1]
    refine Set.ext fun γ => ⟨?_, ?_⟩
    · rintro ⟨θ, rfl⟩; exact ⟨θ - c, by rw [shiftLoop_shiftLoop, add_sub_cancel]⟩
    · rintro ⟨θ, rfl⟩; exact ⟨c + θ, by rw [shiftLoop_shiftLoop]⟩
  refine ⟨?_, ?_⟩
  · have e3 : perOf B' z'.1.1 = perOf B z.1.1 := by rw [perOf, perOf, h]
    have e4 : covOf B' z'.1.1 = covOf B z.1.1 := by rw [covOf, covOf, h]
    have e5 : δ.wt (B'.orbit z'.1.1) = δ.wt (B.orbit z.1.1) := by rw [h]
    simp only [ifaceOrb, EmbeddedOrbit.mk']
    congr 1
    congr 1
  · obtain ⟨m, rfl⟩ := coeCircle_surj c
    exact ⟨m, fun t => (congrFun e1 _).trans (by rw [shiftLoop_apply, loopR, AddCircle.coe_add])⟩

/-- A rotation of the parametrization changes the number `m`. -/
theorem IsIfaceVal.phase {o : WOrbitRN N} {β : ℝ → ℝ} {γ₀ γ₁ : S¹ → RN N} {m : ℝ} (hm : ∀ t, loopR γ₀ t = loopR γ₁ (t + m)) {r : ℝ} {P : W4} {h : (WeightedOrbit.sc o) 0} {vx vy : ℂ → Tgt N}
    (H : IsIfaceVal β o γ₀ r P h vx vy) : IsIfaceVal β o γ₁ r (P.1, P.2.1, P.2.2.1 + m, P.2.2.2) h vx vy := by
  have e1 : ∀ p, ifX o γ₀ P h p = ifX o γ₁ (P.1, P.2.1, P.2.2.1 + m, P.2.2.2) h p := fun p => by
    simp only [ifX, stdEnd, hm]; congr 3; ring
  have e2 : ∀ p, ifY o γ₀ P h p = ifY o γ₁ (P.1, P.2.1, P.2.2.1 + m, P.2.2.2) h p := fun p => by
    simp only [ifY, stdEnd, hm]; congr 3; ring
  refine ⟨fun h0 p hp => ?_, fun h0 p hp hp' => ?_, H.rev⟩
  · rw [← e1, ← e2]; exact H.zero h0 p hp
  · refine (H.neck h0 p hp hp').trans ?_
    simp only [ifNeck, e1, e2]; rfl

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) (lam' : Fin (B'.top + 1) → ℝ)


end MovedPoints

/-! ## 1. The glued map on the discs of an interface pair -/

section RepVal

variable (𝓕) (L)

/-- **The values of the glued map on the lower disc of an interface pair.** -/
theorem repVal_iface_low (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (hx : p.1 ∈ glueDom hB) {c : I} (y : nodalPts (Y c)) (hy : B.IsIface ⟨c, y.1⟩ ⟨c, (partner y).1⟩) {q : ℝ × ℝ} (h0 : 0 ≤ q.1)
    (hd : (𝓕.𝔅.𝒟 c).pt y (expPolar q) ∈ (𝓕.𝔅.𝒟 c).dom (gluePar p.1 c))
    (h1 : p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩) ≠ 0 → q.1 < glLength (parGl (perOf B ⟨c, y.1⟩) (p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩), ifPar hB ⟨(_, _), hy⟩ p.1.2.2))) :
    repVal 𝓕.𝔅 L β p.1 ⟨c, (𝓕.𝔅.𝒟 c).pt y (expPolar q)⟩ = tShift (gluedShift p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩).castSucc)
      (if p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩) = 0 then ifX (ifaceOrb δ L hB ⟨(_, _), hy⟩) (L.emb ∘ L.γ ⟨c, y.1⟩) (ifPar hB ⟨(_, _), hy⟩ p.1.2.2) (ifaceH 𝓕.𝔅 L hB ⟨(_, _), hy⟩ p.1.2.2) q else
        ifNeck β (ifaceOrb δ L hB ⟨(_, _), hy⟩) (L.emb ∘ L.γ ⟨c, y.1⟩) (p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩)) (ifPar hB ⟨(_, _), hy⟩ p.1.2.2) (ifaceH 𝓕.𝔅 L hB ⟨(_, _), hy⟩ p.1.2.2) q) :=
  (vecGlue_proj hβ hd).symm.trans ((isIfaceRead_glueMap 𝓕.𝔅 L (𝓕.agrees_parO p) hβ hx y hy).low q h0 h1)

/-- **The values of the glued map on the upper disc of an interface pair with `r_l = 0`.** -/
theorem repVal_iface_up (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (hx : p.1 ∈ glueDom hB) {c : I} (y : nodalPts (Y c)) (hy : B.IsIface ⟨c, y.1⟩ ⟨c, (partner y).1⟩) {q : ℝ × ℝ} (h0 : 0 ≤ q.1)
    (hd : (𝓕.𝔅.𝒟 c).pt (partner y) (expPolar q) ∈ (𝓕.𝔅.𝒟 c).dom (gluePar p.1 c)) (h1 : p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩) = 0) :
    repVal 𝓕.𝔅 L β p.1 ⟨c, (𝓕.𝔅.𝒟 c).pt (partner y) (expPolar q)⟩ = tShift (gluedShift p.1.1 (ifaceIdx hB ⟨(_, _), hy⟩).succ)
      (ifY (ifaceOrb δ L hB ⟨(_, _), hy⟩) (L.emb ∘ L.γ ⟨c, y.1⟩) (ifPar hB ⟨(_, _), hy⟩ p.1.2.2) (ifaceH 𝓕.𝔅 L hB ⟨(_, _), hy⟩ p.1.2.2) q) :=
  (vecGlue_proj hβ hd).symm.trans (((isIfaceRead_glueMap 𝓕.𝔅 L (𝓕.agrees_parO p) hβ hx y hy).up q h0 fun h => absurd h1 h).trans (if_pos h1))

end RepVal

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) (lam' : Fin (B'.top + 1) → ℝ)


theorem flo_disc {c' : I'} (y : nodalPts (Y' c')) {z : ℂ} (hz : ‖z‖ ≤ 1) : flo hB' ⟨c', (𝓕'.S.G c').𝒟.pt y z⟩ = flo hB' ⟨c', y.1⟩ := by
  rw [← 𝓕'.discs]; exact flo_pt 𝓕'.𝔅 y hz hB'

variable {M lam'} in
/-- **The new map at identified points of a neck** over an interface: `newVal = ϕ(r'_j) ∗ newVal`. -/
theorem Heights.newVal_rev (T : M.Heights lam') {c : I} {y : nodalPts (Y' (D.e c))} (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) {p : (𝓕.PSp N hB) 0} (hp : p ∈ T.W)
    (hr : ∀ l, 0 ≤ p.1.1 l) (hn : M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩) ≠ 0) {a : ℂ} (ha : ((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y) = a) (h0 : a ≠ 0) {q : ℝ × ℝ} (hq : 0 < q.1)
    (hq' : q.1 < glLength a) : M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = tShift (expProfile (M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩)))
      (M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar (glLength a - q.1, glTwist a - q.2)))) := by
  set j := ifaceIdx hB' ⟨(_, _), hI⟩ with hj
  have hpi := Real.two_pi_pos
  have hc' : (D.tgtPar c (M.theta p c)).toPlumbing.at' y = gluingConst a := (M.tgtPar_at p c y).trans (congrArg gluingConst ha)
  have f1 : flo hB' ⟨D.e c, y.1⟩ = j.castSucc := Fin.ext rfl
  have f2 : flo hB' ⟨D.e c, (partner y).1⟩ = j.succ := Fin.ext (by rw [Fin.val_succ]; exact hI.2)
  have hle : ∀ q : ℝ × ℝ, 0 ≤ q.1 → ‖expPolar q‖ ≤ 1 := fun q hq => by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith
  have z0 : expPolar q ≠ 0 := fun h => by have := General.norm_expPolar' q; rw [h, norm_zero] at this; exact (Real.exp_pos _).ne this
  have h1 : (D.tgtPar c (M.theta p c)).toPlumbing.at' y / expPolar q = expPolar (glLength a - q.1, glTwist a - q.2) := by
    rw [hc', div_eq_iff z0, gluingConst_eq h0, ← General.expPolar_add]
    exact congrArg expPolar (Prod.ext (sub_add_cancel _ _).symm (sub_add_cancel _ _).symm)
  have h2 := (proj_pt_partner (𝒟 := (𝓕'.S.G (D.e c)).𝒟) (c := (D.tgtPar c (M.theta p c)).toPlumbing) (x := y) (z := expPolar q) (fun h3 => h0 (gluingConst_eq_zero_iff.1 (hc'.symm.trans h3)))
    (by rw [General.norm_expPolar', Real.exp_lt_one_iff]; nlinarith) ((congrArg norm hc').trans_lt (by rw [norm_gluingConst h0, General.norm_expPolar', Real.exp_lt_exp]; nlinarith))).2
  replace h2 := h2.trans (congrArg (fun ζ => (𝓕'.S.G (D.e c)).𝒟.proj (D.tgtPar c (M.theta p c)).toPlumbing ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) ζ)) h1)
  have h3 : M.oldVal p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = M.oldVal p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar (glLength a - q.1, glTwist a - q.2))) :=
    congrArg (fun ζ => 𝓕.gval L β p c (D.psi c (M.theta p c) ζ)) h2
  have h4 := T.expProfile_newR hp hr hn
  have b8 : flo hB' ⟨D.e c, (𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar (glLength a - q.1, glTwist a - q.2))⟩ = j.succ :=
    (flo_disc (partner y) (hle _ (by simp only; linarith))).trans f2
  have b9 : flo hB' ⟨D.e c, (𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)⟩ = j.castSucc := (flo_disc y (hle q hq.le)).trans f1
  simp only [MovedPoints.newVal]
  rw [h3, b8, b9, tShift_tShift, h4]
  congr 1; ring

variable {M lam'} in
/-- **The new map at an interface with `r'_j(p₀') = 0`.** -/
theorem Heights.exists_isNewIface (T : M.Heights lam') (hβ : IsCutoff β) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O) (hp' : p₀'.1 ∈ glueDom hB')
    {c : I} {y : nodalPts (Y' (D.e c))} (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) (h0 : p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0) :
    ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
      ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) ∧
      ∃ (d : TransData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c)) (O : Set ((𝓕.PSp N hB) 0)) (T₀ : ℝ),
        d.toInterfaceData = M.ifaceData lam' c ⟨(_, _), hJ⟩ (ifaceIdx hB' ⟨(_, _), hI⟩) ∧ d.SmoothAt O p₀ ∧ O ⊆ T.W ∧
        (∀ p ∈ O, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (d.P' p).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) ∧
        ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) → d.r' p = M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩) ∧
          ((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y) = d.a' p ∧
          d.IsNewIface (L.emb ∘ L.γ ⟨c, x.1⟩) β T₀ p (fun z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z)) (fun z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z)) := by
  obtain ⟨x, hJ, hm, hxy, d, O₀, hd, hds, hOo₀, hpO₀, hOW₀, ⟨ρ, hρ, hN₀⟩, key₀⟩ := T.exists_neckPar hβ hO hO' hp' hI h0
  have hθc : ContinuousAt d.θ p₀ := continuousAt_of_isScSmooth hds.isOpen hds.mem hds.θ
  obtain ⟨O, hOs, hOo, hpO⟩ := _root_.mem_nhds_iff.1 ((hOo₀.eventually_mem hpO₀).and ((hθc.eventually hds.U_zero).and ((hθc.prodMk (continuousAt_const (y := (0 : ℂ × ℂ)))).eventually hds.U)))
  have hOO : O ⊆ O₀ := fun p hp => (hOs hp).1
  have hOW := hOO.trans hOW₀
  have hN := fun p hp => hN₀ p (hOO hp)
  have key := fun p hp => key₀ p (hOO hp)
  have hdO : d.SmoothAt O p₀ := by
    have hdm := isScDomain_open (X := 𝓕.PSp N hB) hOo
    exact ⟨hOo, hpO, IsScSmooth.of_subset hdm hOW hds.r, IsScSmooth.of_subset hdm hOW hds.P, IsScSmooth.of_subset hdm hOW hds.h, IsScSmooth.of_subset hdm hOW hds.θ, IsScSmooth.of_subset hdm hOW hds.dm,
      IsScSmooth.of_subset hdm hOW hds.dp, hds.Ax, hds.Ay, hds.U, hds.U_zero, hds.r_zero⟩
  -- `T₀` with `e^{-2πT₀} < ρ`
  obtain ⟨T₀, hT₀, hT₁⟩ : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ Real.exp (-2 * Real.pi * T₀) < ρ := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    exact ((eventually_ge_atTop 0).and (h1.eventually (gt_mem_nhds hρ))).exists
  refine ⟨x, hJ, hm, hxy, d, O, T₀, hd, hdO, hOW, fun p hp => ⟨d.Ax (d.θ p), d.Ay (d.θ p), fun q => d.U (d.θ p, q), ρ, 0, hρ, ?_, (hOs hp).2.1, hN p hp, ?_⟩, fun p hp hr => ?_⟩
  · exact ContDiffAt.comp (0 : ℂ × ℂ) (f := fun q : ℂ × ℂ => (d.θ p, q)) (hOs hp).2.2 (contDiffAt_const.prodMk contDiffAt_id)
  · rw [← show d.P p = ifPar hB ⟨(_, _), hJ⟩ p.1.2.2 from congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.P p) hd, Int.cast_zero, add_zero]
    rfl
  obtain ⟨k1, k2, k3⟩ := key p hp hr
  set l := ifaceIdx hB ⟨(_, _), hJ⟩ with hl
  set j := ifaceIdx hB' ⟨(_, _), hI⟩ with hj
  have hpi := Real.two_pi_pos
  have hpW := hOW hp
  have hpU := T.sub hpW
  have hOp := M.param p hpU
  have hgp := M.glue p hpU
  have hgd : p.1 ∈ glueDom hB := ⟨hgp.mem, hr⟩
  have dr : d.r p = p.1.1 l := congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.r p) hd
  have dP : d.P p = ifPar hB ⟨(_, _), hJ⟩ p.1.2.2 := congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.P p) hd
  have dh : d.h p = ifaceH 𝓕.𝔅 L hB ⟨(_, _), hJ⟩ p.1.2.2 := congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.h p) hd
  have ddm : d.dm p = M.sh lam' p l.castSucc j.castSucc := congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.dm p) hd
  have ddp : d.dp p = M.sh lam' p l.succ j.succ := congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.dp p) hd
  have ka' : ((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y) = d.a' p := k2.trans (by rw [← k1]; rfl)
  have hc' : (D.tgtPar c (M.theta p c)).toPlumbing.at' y = gluingConst (d.a' p) := (M.tgtPar_at p c y).trans (congrArg gluingConst ka')
  have f1 : flo hB' ⟨D.e c, y.1⟩ = j.castSucc := Fin.ext rfl
  have f2 : flo hB' ⟨D.e c, (partner y).1⟩ = j.succ := Fin.ext (by rw [Fin.val_succ]; exact hI.2)
  have ra : d.r p = 0 → d.a' p = 0 := fun h => ka'.symm.trans (k3.2 ((T.newR_eq_zero_iff hpW hm).2 (dr.symm.trans h)))
  have ra' : d.r p ≠ 0 → d.a' p ≠ 0 := fun h h1 => h (dr.trans ((T.newR_eq_zero_iff hpW hm).1 (k3.1 (ka'.trans h1))))
  have hle : ∀ q : ℝ × ℝ, 0 ≤ q.1 → ‖expPolar q‖ ≤ 1 := fun q hq => by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith
  have hpos : ∀ q : ℝ × ℝ, ‖expPolar q‖ < 1 → 0 ≤ q.1 := fun q h => by rw [General.norm_expPolar', Real.exp_lt_one_iff] at h; nlinarith
  have e1 : ∀ q : ℝ × ℝ, T₀ ≤ q.1 → ‖expPolar q‖ < ρ := fun q hq => by
    rw [General.norm_expPolar']; exact (Real.exp_le_exp.2 (by nlinarith)).trans_lt hT₁
  have e2 : ∀ q : ℝ × ℝ, (d.a' p ≠ 0 → q.1 ≤ glLength (d.a' p) - T₀) → (D.tgtPar c (M.theta p c)).toPlumbing.at' y ≠ 0 →
      ‖(D.tgtPar c (M.theta p c)).toPlumbing.at' y‖ / ρ < ‖expPolar q‖ := fun q hq h => by
    have h1 : d.a' p ≠ 0 := fun h1 => h (hc'.trans (by rw [h1, gluingConst_zero]))
    have h2 := hq h1
    rw [hc', norm_gluingConst h1, General.norm_expPolar', div_lt_iff₀ hρ]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hT₁ (Real.exp_pos _))
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  -- the values at points which correspond to `y'`
  have val : ∀ (w : (Y' (D.e c)).S) (u : (Y c).S), u ∈ (𝓕.S.G c).𝒟.dom (D.srcPar c (M.theta p c)).toPlumbing →
      D.psi c (M.theta p c) ((𝓕'.S.G (D.e c)).𝒟.proj _ w) = (𝓕.S.G c).𝒟.proj _ u → M.oldVal p c w = repVal 𝓕.𝔅 L β p.1 ⟨c, u⟩ := fun w u hu h => M.oldVal_eq hβ hpU hu h
  have hdom : ∀ u, u ∈ (𝓕.S.G c).𝒟.dom (D.srcPar c (M.theta p c)).toPlumbing → u ∈ (𝓕.𝔅.𝒟 c).dom (gluePar p.1 c) := fun u hu => by
    rw [congrFun (gluePar_eq hgp hOp) c, 𝓕.discs c]; exact hu
  have low : ∀ q : ℝ × ℝ, T₀ ≤ q.1 → (d.a' p ≠ 0 → q.1 ≤ glLength (d.a' p) - T₀) → M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = tShift (-d.dm p)
      (if p.1.1 l = 0 then ifX (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (L.emb ∘ L.γ ⟨c, x.1⟩) (d.P p) (d.h p) (d.φx p (d.a' p) q) else
        ifNeck β (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (L.emb ∘ L.γ ⟨c, x.1⟩) (d.r p) (d.P p) (d.h p) (d.φx p (d.a' p) q)) := fun q hq hq' => by
    have e0 : expPolar (d.φx p (d.a' p) q) = expPolar q * Complex.exp (d.Ax (d.θ p) + d.U (d.θ p, (expPolar q, (D.tgtPar c (M.theta p c)).toPlumbing.at' y / expPolar q))) := by
      rw [hc']; exact expPolar_endMap _ _ _ _ _
    obtain ⟨-, b2, b3, b4⟩ := (hN p hp).left (expPolar q) (e1 q hq) (e2 q hq')
    replace b2 : ‖expPolar (d.φx p (d.a' p) q)‖ < 1 := (congrArg norm e0).trans_lt b2
    replace b3 : (𝓕.S.G c).𝒟.pt x (expPolar (d.φx p (d.a' p) q)) ∈ (𝓕.S.G c).𝒟.dom (D.srcPar c (M.theta p c)).toPlumbing := by rw [e0]; exact b3
    replace b4 := b4.trans (congrArg (fun ζ => (𝓕.S.G c).𝒟.proj (D.srcPar c (M.theta p c)).toPlumbing ((𝓕.S.G c).𝒟.pt x ζ)) e0.symm)
    have b0 := hpos _ b2
    have b5 := hdom _ b3
    have b6 := val _ _ b3 b4
    rw [← 𝓕.discs c] at b5 b6
    have b7 := repVal_iface_low 𝓕 L hβ hgd x hJ b0 b5 fun h => by
      have h1 := (mem_dom_iff (𝒟 := 𝓕.𝔅.𝒟 c) (x := x) (SmallDiskStructure.pt_mem_cdisk (hle _ b0) (hle _ b0))).1 b5
      have h2 : glPar p.1 s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) ≠ 0 := fun h2 => h ((glPar_iface_eq_zero_iff hgd ⟨(_, _), hJ⟩).1 h2)
      rw [gluePar_at hgd c x, SmallDiskStructure.chart_pt (hle _ b0), norm_gluingConst h2, General.norm_expPolar', Real.exp_lt_exp] at h1
      have h3 := h1 fun h3 => h2 (gluingConst_eq_zero_iff.1 h3)
      rw [show glPar p.1 s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) = _ from glPar_iface p.1 ⟨(_, _), hJ⟩] at h3
      nlinarith
    rw [M.newVal_eq lam' (b6.trans b7), flo_disc y (hle q (hT₀.trans hq)), f1, dr, dP, dh, ddm]
  refine ⟨k1, ka', fun h q hq => ?_, fun h q hq => ?_, fun h q hq hq' => ?_, fun h q hq hq' => ?_⟩
  · have h1 := low q hq fun h1 => absurd (ra h) h1
    rwa [if_pos (dr.symm.trans h), ra h] at h1
  · -- the upper end for `r = 0`
    have e0 : expPolar (d.φy p 0 q) = expPolar q * Complex.exp (d.Ay (d.θ p) - d.U (d.θ p, ((D.tgtPar c (M.theta p c)).toPlumbing.at' y / expPolar q, expPolar q))) := by
      rw [hc', ra h, sub_eq_add_neg]; exact expPolar_endMap _ _ _ _ _
    obtain ⟨-, b2, b3, b4⟩ := (hN p hp).right (expPolar q) (e1 q hq) (e2 q fun h1 => absurd (ra h) h1)
    replace b2 : ‖expPolar (d.φy p 0 q)‖ < 1 := (congrArg norm e0).trans_lt b2
    replace b3 : (𝓕.S.G c).𝒟.pt (partner x) (expPolar (d.φy p 0 q)) ∈ (𝓕.S.G c).𝒟.dom (D.srcPar c (M.theta p c)).toPlumbing := by rw [e0]; exact b3
    replace b4 := b4.trans (congrArg (fun ζ => (𝓕.S.G c).𝒟.proj (D.srcPar c (M.theta p c)).toPlumbing ((𝓕.S.G c).𝒟.pt (partner x) ζ)) e0.symm)
    have b0 := hpos _ b2
    have b5 := hdom _ b3
    have b6 := val _ _ b3 b4
    rw [← 𝓕.discs c] at b5 b6
    have b7 := repVal_iface_up 𝓕 L hβ hgd x hJ b0 b5 (dr.symm.trans h)
    have b8 : flo hB' ⟨D.e c, (𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)⟩ = j.succ := (flo_disc (partner y) (hle q (hT₀.trans hq))).trans f2
    rw [M.newVal_eq lam' (b6.trans b7), b8, dP, dh, ddp]
  · have h1 := low q hq fun _ => hq'
    rwa [if_neg fun h2 => h.ne' (dr.trans h2)] at h1
  · rw [k1]
    exact T.newVal_rev hI hpW hr (fun h4 => ra' h.ne' (ka'.symm.trans (k3.2 h4))) ka' (ra' h.ne') hq hq'

variable {M lam'} in
/-- **The coordinates of the new map at an interface** (12.1, Steps 3, 4): for every interface pair `y` of the second building, over the interface `j`, there are sc-smooth functions
`P' = (c̃^x, c̃^y, m̃, ϑ̃)` and `h'` near `p₀` such that, for `r(p) ≥ 0`, the parameter `ã'(p)` at `y` is the gluing parameter of `(r'_j(p), P'(p))`, and the new map on the two discs has the coordinates
`(r'_j(p), P'(p), h'(p))`. The parameter `r'_j(p₀)` may be `0` or positive. If it is `0`, the angle `ϑ̃(p)` corresponds to the angle `ϑ(p)` at the corresponding interface pair under `φ_p⁻¹`. -/
theorem Heights.exists_ifaceCoord (T : M.Heights lam') (hβ : IsCutoff β) {β₁ : ℝ → ℝ} (hβ₁ : IsCutoff β₁) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O)
    (hp' : p₀'.1 ∈ glueDom hB') (L₁ : BaseLoops B' N) (hL₁ : L₁.emb = L.emb) {c : I} {y : nodalPts (Y' (D.e c))} (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩)
    (horb : p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 → ∀ x : (Y c).S, x ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) → S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1 →
      B'.orbit ⟨D.e c, y.1⟩ = B.orbit ⟨c, x⟩) :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ P' : (𝓕.PSp N hB) 0 → W4, IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const W4) O P' ∧
      (p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) ≠ 0 → P' p₀ = ifPar hB' ⟨(_, _), hI⟩ p₀'.1.2.2) ∧
      (p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 → ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
        ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) ∧
        ∀ p ∈ O, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (P' p).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) ∧
      ∃ h' : (𝓕.PSp N hB) 0 → (WeightedOrbit.sc (ifaceOrb δ L₁ hB' ⟨(_, _), hI⟩)) 0, IsScSmooth (E := 𝓕.PSp N hB) O h' ∧ ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) →
        M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩) < 1 ∧ (M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩), P' p) ∈ parOpen (perOf B' ⟨D.e c, y.1⟩) ∧
        ((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y) = parGl (perOf B' ⟨D.e c, y.1⟩) (M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩), P' p) ∧
        IsIfaceVal β₁ (ifaceOrb δ L₁ hB' ⟨(_, _), hI⟩) (L₁.emb ∘ L₁.γ ⟨D.e c, y.1⟩) (M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩)) (P' p) (h' p)
          (fun z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z)) (fun z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z)) := by
  set j := ifaceIdx hB' ⟨(_, _), hI⟩ with hj
  have hap : ‖(𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' (partner y)‖ = ‖(𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y‖ := congrArg norm (PlumbingPar.at_partner (X := Y' (D.e c)) _ y)
  have hreg : GlueReg p₀'.1 := .of_mem hp'
  have hat : (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = gluingConst (parGl (perOf B' ⟨D.e c, y.1⟩) (p₀'.1.1 j, ifPar hB' ⟨(_, _), hI⟩ p₀'.1.2.2)) := by
    rw [← congrFun (gluePar_eq hreg hO') (D.e c)]
    exact (gluePar_at hp' (D.e c) y).trans (congrArg gluingConst (glPar_iface p₀'.1 ⟨(_, _), hI⟩))
  by_cases h0 : p₀'.1.1 j = 0
  · -- `r'_j(p₀') = 0`
    obtain ⟨x, hJ, hm, ⟨hx0, hxy⟩, d, O, T₀, hd, hds, hOW, hang, key⟩ := T.exists_isNewIface hβ hO hO' hp' hI h0
    obtain ⟨ho, m, hm'⟩ := ifaceOrb_congr (δ := δ) (hB := hB) (hB' := hB') hL₁ ⟨(_, _), hJ⟩ ⟨(_, _), hI⟩ (horb h0 x.1 ((nodal_mem_dom_iff _).2 hx0) hxy)
    have hz : (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = 0 := by rw [hat, h0]; exact gluingConst_eq_zero_iff.2 (orbitGluing_zero _ _ _)
    have hz' : ‖(𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y‖ = 0 := (congrArg norm hz).trans norm_zero
    have dr : ∀ p, d.r p = p.1.1 (ifaceIdx hB ⟨(_, _), hJ⟩) := fun p => congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.r p) hd
    obtain ⟨O₁, hO₁, hpO, hs, hr', hP', h', hh', hv⟩ := exists_ifaceTransition d hβ hβ₁ (mem_ifaceOrb δ L hB ⟨(_, _), hJ⟩) (fun m => δ.wt_lt _ m) hds
      (vx := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z)) (vy := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z)) T₀
      (K := {p | ∀ l, 0 ≤ p.1.1 l}) (fun p hp => (hp _).trans_eq (dr p).symm) (fun p hp hr => (key p hp hr).2.2)
      (fun z z0 z1 => T.scAt_newVal_disc hβ y z0 z1 (hz'.trans_lt (norm_pos_iff.2 z0)))
      (fun z z0 z1 => T.scAt_newVal_disc hβ (partner y) z0 z1 ((hap.trans hz').trans_lt (norm_pos_iff.2 z0)))
    have tr : ∀ (o o' : WOrbitRN N) (_ : o' = o) (h' : (𝓕.PSp N hB) 0 → (WeightedOrbit.sc o) 0), IsScSmooth (E := 𝓕.PSp N hB) O₁ h' → ∃ h'' : (𝓕.PSp N hB) 0 → (WeightedOrbit.sc o') 0,
        IsScSmooth (E := 𝓕.PSp N hB) O₁ h'' ∧ ∀ p r P γ vx vy, IsIfaceVal β₁ o γ r P (h' p) vx vy → IsIfaceVal β₁ o' γ r P (h'' p) vx vy := by
      rintro o _ rfl h' hh'; exact ⟨h', hh', fun _ _ _ _ _ _ h => h⟩
    obtain ⟨h'', hh'', hv''⟩ := tr _ _ ho h' hh'
    have hT : perOf B' ⟨D.e c, y.1⟩ = perOf B ⟨c, x.1⟩ := congrArg (fun o : WOrbitRN N => o.T) ho
    refine ⟨O₁, hO₁, hpO, hs.trans hOW, fun p => ((d.P' p).1, (d.P' p).2.1, (d.P' p).2.2.1 + m, (d.P' p).2.2.2), ?_, fun h => absurd h0 h, fun _ => ⟨x, hJ, hm, ⟨hx0, hxy⟩, fun p hp => hang p (hs hp)⟩, h'', hh'', fun p hp hr => ?_⟩
    · exact isScSmooth_contDiff_comp (isScDomain_open (X := 𝓕.PSp N hB) hO₁) hP' (g := fun P : W4 => ((P.1, P.2.1, P.2.2.1 + m, P.2.2.2) : W4)) (by fun_prop)
    · obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hv p hp hr
      obtain ⟨b1, b2, -⟩ := key p (hs hp) hr
      rw [← b1, hT]
      exact ⟨a2, a4, b2, hv'' _ _ _ _ _ _ (a5.phase hm')⟩
  · -- `r'_j(p₀') > 0`
    have hpos : 0 < p₀'.1.1 j := lt_of_le_of_ne (hp'.2 j) (Ne.symm h0)
    have hnone : ifaceMatch p₀.1.1 p₀'.1.1 j = none := by
      rcases h : ifaceMatch p₀.1.1 p₀'.1.1 j with _ | l
      · rfl
      · exact absurd (ifaceMatch_eq_some_iff.1 h).1 h0
    have hdW := isScDomain_open (X := 𝓕.PSp N hB) T.isOpen_W
    have hr : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℝ) T.W fun p => M.newR lam' p j := isScSmooth_contDiff_comp hdW T.isScSmooth_newR (g := fun r : Fin B'.top → ℝ => r j) (contDiff_apply ℝ ℝ j)
    have ha : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℂ) T.W fun p => M.nodePar p c y := IsScSmooth.of_subset hdW T.sub (M.isScSmooth_nodePar c y)
    have ha₀ : M.nodePar p₀ c y = parGl (perOf B' ⟨D.e c, y.1⟩) (M.newR lam' p₀ j, ifPar hB' ⟨(_, _), hI⟩ p₀'.1.2.2) := by
      rw [M.nodePar_start hO hO', T.start]; exact glPar_iface p₀'.1 ⟨(_, _), hI⟩
    have hP0 : (M.newR lam' p₀ j, ifPar hB' ⟨(_, _), hI⟩ p₀'.1.2.2) ∈ parOpen (perOf B' ⟨D.e c, y.1⟩) := by rw [T.start]; exact hp'.1.2.2 ⟨(_, _), hI⟩
    have hr0 : 0 < M.newR lam' p₀ j := by rw [T.start]; exact hpos
    have hane : M.nodePar p₀ c y ≠ 0 := by rw [ha₀]; exact fun h => hr0.ne' ((orbitGluing_eq_zero_iff hP0.1 _).1 h)
    have hlen : 4 < glLength (M.nodePar p₀ c y) := Neck.four_lt_glLength hane (by rw [M.nodePar_start hO hO']; exact hreg.lt _)
    have hdom : ∀ z : ℂ, Real.exp (-2 * Real.pi * (glLength (M.nodePar p₀ c y) / 2 + 2)) ≤ ‖z‖ → ‖(𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y‖ < ‖z‖ := fun z hz => by
      rw [M.plumb_start hO, norm_gluingConst hane]
      refine lt_of_lt_of_le (Real.exp_lt_exp.2 ?_) hz
      nlinarith [Real.pi_pos]
    have hz0 : ∀ z : ℂ, Real.exp (-2 * Real.pi * (glLength (M.nodePar p₀ c y) / 2 + 2)) ≤ ‖z‖ → z ≠ 0 := fun z hz h => by rw [h, norm_zero] at hz; exact absurd hz (not_le.2 (Real.exp_pos _))
    obtain ⟨O₁, hO₁, hpO, hs, P', hP', hP0', h', hh', hv⟩ := exists_ifaceFinite (o := ifaceOrb δ L₁ hB' ⟨(_, _), hI⟩) hβ₁ (mem_ifaceOrb δ L₁ hB' ⟨(_, _), hI⟩) T.isOpen_W T.mem_W hr ha
      (P₀ := ifPar hB' ⟨(_, _), hI⟩ p₀'.1.2.2) hP0 hr0 ha₀ (K := {p | ∀ l, 0 ≤ p.1.1 l})
      (vx := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z)) (vy := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z))
      (fun p hp hr q hq hq' => T.newVal_rev hI hp hr (T.newR_pos_of_none hp hnone).ne' rfl (fun h => by
        have h2 : q.1 < glLength (0 : ℂ) := by rw [← h]; exact hq'
        rw [glLength, norm_zero, expProfile, inv_zero, Real.exp_zero] at h2
        have := Real.add_one_le_exp (1 : ℝ); linarith) hq hq')
      (fun z z0 z1 => T.scAt_newVal_disc hβ y (hz0 z z0) z1 (hdom z z0))
      (fun z z0 z1 => T.scAt_newVal_disc hβ (partner y) (hz0 z z0) z1 (hap.trans_lt (hdom z z0))) (by linarith)
    have h1 : M.newR lam' p₀ j < 1 := by rw [T.start]; exact hp'.1.2.1 j
    obtain ⟨O₂, hO₂s, hO₂, hx₂⟩ := _root_.mem_nhds_iff.1 ((hO₁.eventually_mem hpO).and ((continuousAt_of_isScSmooth T.isOpen_W T.mem_W hr).eventually (gt_mem_nhds h1)))
    have hd₂ := isScDomain_open (X := 𝓕.PSp N hB) hO₂
    have hs₂ : O₂ ⊆ O₁ := fun p hp => (hO₂s hp).1
    refine ⟨O₂, hO₂, hx₂, hs₂.trans hs, P', IsScSmooth.of_subset hd₂ hs₂ hP', fun _ => hP0', fun h => absurd h h0, h', IsScSmooth.of_subset hd₂ hs₂ hh', fun p hp hr => ?_⟩
    obtain ⟨-, b2, b3, b4⟩ := hv p (hs₂ hp)
    exact ⟨(hO₂s hp).2, b2, b3.symm, b4 hr⟩

end MovedPoints

end BuildingFamily

end SFT
