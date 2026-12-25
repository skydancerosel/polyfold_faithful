import SFT.Building.HeightChange
import SFT.Building.DecoratedNodes
import SFT.Orbit.StandardMapsExample

/-!
# The change of the heights: the necks at the interfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10.

Let `φ_p : S_{ã(p)} → S'_{ã'(p)}` be the isomorphisms of `MovedPoints`, and `r'(p)`, `σ_{ij}(p)` the new parameters and shifts of `HeightChange.lean`. At an interface the parameter `ã'(p)` of the
neck is given by `r'(p)`.

* **`MovedPoints.exists_neck`**: a nodal point `y` of `Ψ'(p₀')` with parameter `0` corresponds to a nodal point `x` of `Ψ(p₀)`, and the maps `φ_p⁻¹` have the normal form at `x`, `y` and at the partners.
* **`MovedPoints.exists_ifaceNeck`**: if `y` belongs to the interface `j` with `r'_j(p₀') = 0`, then `x` belongs to the corresponding interface `l`.
* **`MovedPoints.neckFamily`**: the hypotheses `NeckFamily` of the transition at one interface or node are satisfied for `φ_p⁻¹`.
* `MovedPoints.ifaceData`, **`Heights.smoothAt_ifaceData`**: the data `(r, (c^x, c^y, m, ϑ), h, θ, d₋, d₊)` of the transition at an interface pair, with `d₋ = σ_{l,j}`, `d₊ = σ_{l+1,j+1}`.
* **`Heights.exists_neckPar`**: for `r(p) ≥ 0`, near `p₀`, the parameter `ã'(p)` at an interface pair over `j` is that of `(r'_j(p), (c̃^x, c̃^y, m̃, ϑ̃)(p))`; so `|ã'(p)| = ρ_T(r'_j(p), c̃^y - c̃^x)`, and it
  is `0` if and only if `r'_j(p) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

/-! ## 1. The parameters of the necks as functions of `(ã, v, x)` -/

namespace MoveData

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S)

/-- The parameters `ã` of the domain. -/
def srcPar (c : I) (w : D.WSp c) : GluingPar (Y c) := (ptTau (𝓕.T.F c) (D.y c) w).1

/-- The parameters `ã'` of the target. -/
def tgtPar (c : I) (w : D.WSp c) : GluingPar (Y' (D.e c)) := (𝓕'.T.F (D.e c)).a ((D.g c).μ (ptTau (𝓕.T.F c) (D.y c) w))

/-- The inverse isomorphisms `φ⁻¹ : S'_{ã'} → S_ã`. -/
def psi (c : I) (w : D.WSp c) : (𝓕'.S.G (D.e c)).𝒟.Glued (D.tgtPar c w).toPlumbing → (𝓕.S.G c).𝒟.Glued (D.srcPar c w).toPlumbing := (D.g c).inv (ptTau (𝓕.T.F c) (D.y c) w)

theorem srcPar_at {c : I} {w : D.WSp c} (hw : w.1 ∈ (𝓕.T.F c).O) (x : nodalPts (Y c)) : (D.srcPar c w).toPlumbing.at' x = gluingConst (w.1.1 (nodeOf x)) :=
  congrArg (fun q : (𝓕.T.F c).Param => gluingConst (q.1 (nodeOf x))) (optO_val (𝓕.T.F c) hw)

end MoveData

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP)

theorem tgtPar_at (p : (𝓕.PSp N hB) 0) (c : I) (y : nodalPts (Y' (D.e c))) : (D.tgtPar c (M.theta p c)).toPlumbing.at' y = (𝓕'.T.plumb (M.par p) (D.e c)).at' y := by
  have h : ((𝓕'.T.F (D.e c)).c .exponential (M.par p (D.e c))) = (𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c)) := by rw [M.par_apply]
  exact (congrArg (fun a : PlumbingPar (Y' (D.e c)) => a.at' y) h).symm

/-- Points which correspond under `φ_{p₀}⁻¹` correspond under `Φ₀`. -/
theorem ψ_of_psi (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) {c : I} {y : (Y' (D.e c)).S} {x : (Y c).S} (hy : y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (D.tgtPar c (M.theta p₀ c)).toPlumbing)
    (h : D.psi c (M.theta p₀ c) ((𝓕'.S.G (D.e c)).𝒟.proj _ y) = (𝓕.S.G c).𝒟.proj _ x) :
    y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y := by
  have h2 : ∀ t, t = ptPar (𝓕.T.F c) (𝓕.parO p₀ c) (D.y c) → y ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ t)) →
      (D.g c).inv t ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ t)) y) = (𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par t.1) x →
      y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) ∧ (D.χ c).φ ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) x) = (𝓕'.S.G (D.e c)).𝒟.proj (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) y := by
    rintro _ rfl a1 a2
    exact (D.g c).start_φ' a1 ((congrArg ((D.g c).φ _) a2.symm).trans (((D.g c).inv_apply (D.g c).smooth.self_of_nhds).2 _))
  have h3 : D.tau K' (p₀, M.x p₀) c = ptPar (𝓕.T.F c) (𝓕.parO p₀ c) (D.y c) := by rw [M.start]; exact D.tau_base K' hP hO c
  obtain ⟨b1, b2⟩ := h2 _ h3 hy h
  exact ⟨b1, (D.eq c _).trans (congrArg (Sigma.mk (D.e c)) b2)⟩

/-- **The normal form at a node with parameter `0`**: a nodal point `y` of the target with parameter `0` at `p₀` corresponds to a nodal point `x`, and `φ_p⁻¹` has the form `NeckFactorAt` at `y`, `x` and
at the partners. -/
theorem exists_neck (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) {c : I} {y : nodalPts (Y' (D.e c))} (h : (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = 0) : ∃ x : nodalPts (Y c),
    NeckFactorAt (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c) (M.theta p₀ c) y x ∧
    NeckFactorAt (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c) (M.theta p₀ c) (partner y) (partner x) ∧
    (𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1 ∧
    S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c (partner x).1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) (partner y).1 := by
  have h0 : (D.tgtPar c (M.theta p₀ c)).toPlumbing.at' y = 0 := (M.tgtPar_at p₀ c y).trans (by rw [M.par_start hO]; exact h)
  obtain ⟨x, h1, h2⟩ := (M.smoothIsoAt p₀ M.mem_U _ (M.mem_V _ M.mem_U) c).nodes' y h0
  have h3 := (M.ψ_of_psi hO ((nodal_mem_dom_iff _).2 h1.at_eq) h1.node)
  have h4 := (M.ψ_of_psi hO ((nodal_mem_dom_iff _).2 h2.at_eq) h2.node)
  exact ⟨x, h1, h2, h1.at_eq', h3.2, h4.2⟩

omit [∀ c, Fintype (markedPieces B' P' c).marks] in
/-- **Corresponding interfaces**: if `y` belongs to the interface `j` of the target with `r'_j(p₀') = 0`, then the corresponding nodal point `x` belongs to the corresponding interface. -/
theorem iface_of_neck {c : I} {y : nodalPts (Y' (D.e c))} {x : nodalPts (Y c)} (hy : (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = 0) (hx : (𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0)
    (h1 : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) (h2 : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c (partner x).1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) (partner y).1)
    (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) (h0 : p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0) :
    ∃ hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩, ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) := by
  have f1 := S.floor _ _ ((nodal_mem_dom_iff _).2 hx) _ _ ((nodal_mem_dom_iff _).2 hy) h1
  have f2 := S.floor _ _ ((nodal_mem_dom_iff _).2 ((PlumbingPar.at_partner (X := Y c) _ x).trans hx)) _ _ ((nodal_mem_dom_iff _).2 ((PlumbingPar.at_partner (X := Y' (D.e c)) _ y).trans hy)) h2
  have f3 : floorIndex p₀'.1.1 (B'.floor ⟨D.e c, (partner y).1⟩) = floorIndex p₀'.1.1 (B'.floor ⟨D.e c, y.1⟩) + 1 := by
    have h3 := floorIndex_succ_of_eq h0
    have h4 := hI.2
    rw [h4]; exact h3
  have hn : s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
  have hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩ := by
    rcases hB.floor_node _ _ hn with h3 | h3 | h3
    · have h4 := congrArg (floorIndex p₀.1.1) h3
      omega
    · exact h3
    · have h4 := floorIndex_mono p₀.1.1 (show B.floor ⟨c, (partner x).1⟩ ≤ B.floor ⟨c, x.1⟩ by have := h3.2; omega)
      omega
  refine ⟨hJ, ifaceMatch_eq_some_iff.2 ⟨h0, ?_, f1.symm⟩⟩
  by_contra h3
  have h4 := floorIndex_succ_of_ne h3
  have h5 : floorIndex p₀.1.1 (B.floor ⟨c, (partner x).1⟩) = floorIndex p₀.1.1 (B.floor ⟨c, x.1⟩) := by rw [hJ.2]; exact h4
  omega

/-! ## 2. The families of necks -/

/-- **The hypotheses on the family of isomorphisms are satisfied** at `y`, `x`, for a parameter `a(p)` which is that of the neck at `x`. -/
theorem neckFamily (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) {c : I} {y : nodalPts (Y' (D.e c))} {x : nodalPts (Y c)}
    (h1 : NeckFactorAt (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c) (M.theta p₀ c) y x)
    (h2 : NeckFactorAt (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c) (M.theta p₀ c) (partner y) (partner x))
    {a : (𝓕.PSp N hB) 0 → ℂ} {K O : Set ((𝓕.PSp N hB) 0)} (hOU : O ⊆ M.U) (ha : ∀ p ∈ O, p ∈ K → a p = (𝓕.famPar p c).1 (nodeOf x)) :
    NeckFamily (X := 𝓕.PSp N hB) (fun p => M.theta p c) a K O p₀ (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 y x id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c)
      fun p => M.theta p c where
  neck := h1
  neck_partner := h2
  cont := Eventually.of_forall fun _ => continuousAt_id
  cont' := by
    obtain ⟨C, a1, a2⟩ := (M.smoothIsoAt p₀ M.mem_U _ (M.mem_V _ M.mem_U) c).par'
    filter_upwards [a1, a2.eventually_nhds] with t b1 b2
    have b3 : ContinuousAt (fun s => gluingConst (C s (nodeOf y))) t := continuous_gluingConst.continuousAt.comp ((continuous_apply _).continuousAt.comp b1.continuousAt)
    exact b3.congr (b2.mono fun s hs => congrArg (fun q : (Y' (D.e c)).nodes → ℂ => gluingConst (q (nodeOf y))) hs.symm)
  dense := by
    obtain ⟨A, Bf, U, ρ, -, -, -, -, -, -, -, h3⟩ := h1
    have h4 : ∀ᶠ w : D.WSp c in 𝓝 (M.theta p₀ c), w.1 ∈ (𝓕.T.F c).O := continuousAt_fst.eventually ((𝓕.T.F c).isOpen_O.mem_nhds (hO c))
    filter_upwards [h3.eventually_nhds, h4.eventually_nhds] with t b1 b2 _
    have b3 : IsOpenMap fun w : D.WSp c => w.1.1 (nodeOf x) := (isOpenMap_eval _).comp (isOpenMap_fst.comp isOpenMap_fst)
    have b4 : ∃ᶠ z in 𝓝 (t.1.1 (nodeOf x)), z ≠ (0 : ℂ) := by
      rcases eq_or_ne (t.1.1 (nodeOf x)) 0 with h0 | h0
      · rw [h0]; exact frequently_iff_neBot.2 (NormedField.nhdsNE_neBot (0 : ℂ))
      · exact (isOpen_ne.eventually_mem h0).frequently
    refine ((Filter.frequently_map.1 (b4.filter_mono (b3.nhds_le t))).and_eventually (b1.and b2)).mono fun s ⟨d1, d2, d3⟩ d4 => d1 ?_
    have d5 := d2.1
    rw [d4, zero_mul] at d5
    exact gluingConst_eq_zero_iff.1 ((D.srcPar_at d3 x).symm.trans d5)
  cont_τ := M.continuousAt_theta M.mem_U c
  eq_θ _ _ := rfl
  par p hp hK := (D.srcPar_at (M.param p (hOU hp) c) x).trans (congrArg gluingConst (ha p hp hK).symm)

variable (lam' : Fin (B'.top + 1) → ℝ)

/-- **The data of the transition at an interface pair** `z` of the first building, on the piece `c`, over the interface `j` of the second one: `r = r_l`, `(c^x, c^y, m, ϑ)`, the remainder `h`, the
parameter `θ_c(p)` of the isomorphism, and the shifts `d₋ = σ_{l,j}`, `d₊ = σ_{l+1,j+1}`. -/
def ifaceData (c : I) (z : IfacePair B) (j : Fin B'.top) : InterfaceData (ifaceOrb δ L hB z) (𝓕.PSp N hB) (D.WSp c) where
  r p := p.1.1 (ifaceIdx hB z)
  P p := ifPar hB z p.1.2.2
  h p := ifaceH 𝓕.𝔅 L hB z p.1.2.2
  θ p := M.theta p c
  dm p := M.sh lam' p (ifaceIdx hB z).castSucc j.castSucc
  dp p := M.sh lam' p (ifaceIdx hB z).succ j.succ

namespace Heights

variable {M lam'} (T : M.Heights lam')

/-- **The data are sc-smooth near `p₀`.** -/
theorem smoothAt_ifaceData (c : I) {z : IfacePair B} {j : Fin B'.top} (h : ifaceMatch p₀.1.1 p₀'.1.1 j = some (ifaceIdx hB z)) : (M.ifaceData lam' c z j).SmoothAt T.W p₀ := by
  have hd : IsScDomain (E := 𝓕.PSp N hB) T.W := Orbit.isScDomain_of_isOpen T.isOpen_W
  have h1 : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB N) T.W fun p => p.1 := (fstSc _ _).isScSmooth hd
  have h2 := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_ifQ z) h1 (mapsTo_univ _ _)
  have h3 := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_gV (δ := δ) (hB := hB) (N := N)) h1 (mapsTo_univ _ _)
  have h4 := ifaceMatch_floors h
  exact ⟨T.isOpen_W, T.mem_W, isScSmooth_contDiff_comp hd h2 (g := fun q : ℝ × W4 => q.1) contDiff_fst, isScSmooth_contDiff_comp hd h2 (g := fun q : ℝ × W4 => q.2) contDiff_snd,
    IsScSmooth.comp (g := ifaceH 𝓕.𝔅 L hB z) hd (isScDomain_univ _) (isScSmooth_ifaceH 𝓕.𝔅 L hB z) h3 (mapsTo_univ _ _),
    isScSmooth_of_contDiffOn T.isOpen_W fun m => (M.contDiffOn_theta m c).mono fun p hp => T.sub hp, T.isScSmooth_sh h4.1, T.isScSmooth_sh h4.2, (ifaceMatch_eq_some_iff.1 h).2.1⟩

/-- **The parameters of the necks at the interfaces are those of `r'`.** Let `y` be a point of an interface pair over `j` with `r'_j(p₀') = 0`. Near `p₀`, for `r(p) ≥ 0`, the parameter `ã'(p)` at `y` is
the parameter of `(r'_j(p), (c̃^x, c̃^y, m̃, ϑ̃)(p))`, where `c̃^x, …` are sc-smooth functions. So `|ã'(p)| = ρ_T(r'_j(p), c̃^y - c̃^x)`, with the period `T` of the orbit, and `ã'(p) = 0` if and only if
`r'_j(p) = 0`. The functions `A^x`, `A^y`, `U` of the data are those of the normal form of `φ_p⁻¹` on the neck. -/
theorem exists_neckPar (hβ : IsCutoff β) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O) (hp' : p₀'.1 ∈ glueDom hB') {c : I} {y : nodalPts (Y' (D.e c))}
    (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) (h0 : p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0) :
    ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
      ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) ∧
      ∃ (d : TransData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c)) (O : Set ((𝓕.PSp N hB) 0)),
        d.toInterfaceData = M.ifaceData lam' c ⟨(_, _), hJ⟩ (ifaceIdx hB' ⟨(_, _), hI⟩) ∧ d.SmoothAt T.W p₀ ∧ IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧
        (∃ ρ, 0 < ρ ∧ ∀ p ∈ O, IsNeckForm (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (d.Ax (d.θ p)) (d.Ay (d.θ p)) (fun q => d.U (d.θ p, q)) ρ) ∧
        ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) → d.r' p = M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩) ∧
          ((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y) = parGl (perOf B ⟨c, x.1⟩) (M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩), d.P' p) ∧
          (((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y) = 0 ↔ M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩) = 0) := by
  have hy : (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = 0 := by
    rw [← congrFun (gluePar_eq (.of_mem hp') hO') (D.e c)]
    refine (gluePar_at hp' (D.e c) y).trans (gluingConst_eq_zero_iff.2 ?_)
    exact (glPar_iface_eq_zero_iff hp' ⟨(_, _), hI⟩).2 h0
  obtain ⟨x, h1, h2, hx, h3, h4⟩ := M.exists_neck hO hy
  obtain ⟨hJ, hm⟩ := iface_of_neck hy hx h3 h4 hI h0
  have hds := T.smoothAt_ifaceData c hm
  have ha : ∀ p : (𝓕.PSp N hB) 0, (M.ifaceData lam' c ⟨(_, _), hJ⟩ (ifaceIdx hB' ⟨(_, _), hI⟩)).a p = (𝓕.famPar p c).1 (nodeOf x) := fun p => by
    have h5 : (𝓕.famPar p c).1 (nodeOf x) = glPar p.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) := rfl
    rw [h5, nodeOf_eq]
    exact (glPar_iface p.1 ⟨(_, _), hJ⟩).symm
  have H := M.neckFamily hO h1 h2 (a := (M.ifaceData lam' c ⟨(_, _), hJ⟩ (ifaceIdx hB' ⟨(_, _), hI⟩)).a) (K := {p | 0 ≤ (M.ifaceData lam' c ⟨(_, _), hJ⟩ (ifaceIdx hB' ⟨(_, _), hI⟩)).r p}) T.sub fun p _ _ => ha p
  obtain ⟨d, hd, hds', ρ, T₀, O, hρ, hO₁, hpO, hOW, key⟩ := H.exists_transData (β := β) hβ (mem_ifaceOrb δ L hB ⟨(_, _), hJ⟩) (Classical.arbitrary stdPair.X.Dec) (Classical.arbitrary stdPair.Y.Dec)
    (Classical.arbitrary stdPair.X.Dec) (Classical.arbitrary stdPair.Y.Dec) hds
  obtain ⟨A, Bf, U, ρ', -, -, -, -, -, -, -, h5⟩ := h1
  obtain ⟨O₂, hO₂, hO₂o, hpO₂⟩ := _root_.mem_nhds_iff.1 ((M.continuousAt_theta M.mem_U c).eventually h5)
  refine ⟨x, hJ, hm, ⟨hx, h3⟩, d, O ∩ O₂, hd, hds', hO₁.inter hO₂o, ⟨hpO, hpO₂⟩, inter_subset_left.trans hOW, ⟨ρ, hρ, fun p hp => (key p hp.1).1⟩, fun p hp hr => ?_⟩
  have e0 : d.r' p = M.newR lam' p (ifaceIdx hB' ⟨(_, _), hI⟩) := by
    rw [M.newR_of_match lam' hm]
    exact congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => SFT.newR (d₀.r p) (d₀.dm p) (d₀.dp p)) hd
  have e1 := ((key p hp.1).2 (by rw [show d.r p = p.1.1 (ifaceIdx hB ⟨(_, _), hJ⟩) from congrArg (fun d₀ : InterfaceData (ifaceOrb δ L hB ⟨(_, _), hJ⟩) (𝓕.PSp N hB) (D.WSp c) => d₀.r p) hd]; exact hr _)).1
  have e2 : (D.tgtPar c (M.theta p c)).toPlumbing.at' y = gluingConst (((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y)) := M.tgtPar_at p c y
  refine ⟨e0, (gluingConst_inj (e2.symm.trans e1)).trans (by rw [← e0]; rfl), fun h6 => ?_, fun h6 => ?_⟩
  · have e3 : (D.srcPar c (M.theta p c)).toPlumbing.at' x = 0 := by
      refine (hO₂ hp.2).1.trans ?_
      exact mul_eq_zero_of_left (e2.trans ((congrArg gluingConst h6).trans gluingConst_zero)) _
    have e4 := gluingConst_eq_zero_iff.1 ((D.srcPar_at (M.param p (T.sub (hOW hp.1)) c) x).symm.trans e3)
    have e5 : parGl (perOf B ⟨c, x.1⟩) (p.1.1 (ifaceIdx hB ⟨(_, _), hJ⟩), ifPar hB ⟨(_, _), hJ⟩ p.1.2.2) = 0 := (ha p).trans e4
    refine (T.newR_eq_zero_iff (hOW hp.1) hm).2 ((orbitGluing_eq_zero_iff ?_ _).1 e5)
    exact ((M.glue p (T.sub (hOW hp.1))).mem.2.2 ⟨(_, _), hJ⟩).1
  · refine (gluingConst_inj (e2.symm.trans e1)).trans ?_
    change parGl _ (d.r' p, d.P' p) = 0
    rw [e0, h6]; exact orbitGluing_zero _ _ _

end Heights

end MovedPoints

end BuildingFamily

end SFT
