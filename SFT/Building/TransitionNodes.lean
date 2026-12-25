import SFT.Building.TransitionCore
import SFT.Building.HeightNecks
import SFT.Building.BuildingRetraction

/-!
# The transition between two charts: the new map near the nodes inside the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1 (Step 3) and 12.2. The nodal pairs are those of the
second building which are not interface pairs, with gluing parameter `0` or not at the starting point.

* `scAt_symm`: a family of maps which is sc-smooth near a point of a surface, in a holomorphic coordinate.
* `exists_gluedNode`: families of maps on necks of positive radius are sc-smooth in the coordinates `(a', 0, h')`.
* `BuildingFamily.isNodeRead_gval`: the glued map on the neck of a node inside a floor.
* `MovedPoints.nodePar`, `isScSmooth_nodePar`, `nodePar_start`: the new gluing parameter `a'(p)`; `newVal_partner`: the new map at identified points of the neck.
* **`Heights.exists_nodeCoord`**: near `p₀` there is an sc-smooth `v = (b', h')` such that the new map on the two discs of the node is the element with the coordinates `(a', b', h')`;
  `Heights.exists_floorNodeCoord`: the same for a nodal pair given as an element of `FloorNode B'`.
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

private instance finrankE2n : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩
private instance finrankCCn : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-! ## 1. Families of maps in the coordinates of a disc -/

section Disc

variable {m : ℕ} {S : NodalSurface m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}

/-- **A family of maps which is sc-smooth near a point, read in a holomorphic chart.** -/
theorem scAt_symm {φ : OpenPartialHomeomorph S.S ℂ} (hφ : P1soHolChart S φ) {F : X 0 → S.S → V} {x₀ : X 0} {z : ℂ} (hz : z ∈ φ.target)
    (hF : SurfScAt (A := E2) (E := V) δ h0 hmono F x₀ (φ.symm z)) : ScAt δ h0 hmono (fun x z => F x (φ.symm z)) x₀ z := by
  have h1 := surfScAt_vec.1 hF
  set y₀ := φ.symm z with hy₀
  have hy : y₀ ∈ φ.source := φ.map_target hz
  have s1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := hφ.smooth_symm z hz
  have hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun w => toPlane (A := E2) y₀ (φ.symm w)) w := by
    filter_upwards [φ.open_target.mem_nhds hz, s1.continuousAt.eventually (contMDiffAt_toPlane (A := E2) y₀)] with w h2 h3
    exact (ContMDiffAt.comp w h3 (hφ.smooth_symm w h2)).contDiffAt
  have hi : Function.Injective (fderiv ℝ (fun w => toPlane (A := E2) y₀ (φ.symm w)) z) := by
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => toPlane (A := E2) y₀ (φ.symm w)) z = _ :=
      mfderiv_comp (g := toPlane (A := E2) y₀) (f := φ.symm) z ((contMDiffAt_toPlane (A := E2) y₀).self_of_nhds.mdifferentiableAt (by simp)) (s1.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv, h3]
    refine (injective_mfderiv_toPlane (A := E2) y₀).comp ?_
    have h4 := mfderiv_comp (g := φ) (f := φ.symm) z ((hφ.smooth y₀ hy).mdifferentiableAt (by simp)) (s1.mdifferentiableAt (by simp))
    have h5 : φ ∘ φ.symm =ᶠ[𝓝 z] id := by filter_upwards [φ.open_target.mem_nhds hz] with w hw using φ.right_inv hw
    rw [h5.mfderiv_eq, mfderiv_id] at h4
    exact Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y₀) fun v => (congrArg (fun L => L v) h4).symm
  have h2 := h1.comp (P := ℝ) (z₀ := z) isOpen_univ (mem_univ x₀) (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_univ _) (0 : ℝ))
    (G := fun w => toPlane (A := E2) y₀ (φ.symm w.2)) ((continuous_snd.tendsto ((0 : ℝ), z)).eventually hs |>.mono fun w hw =>
      ContDiffAt.comp (g := fun w => toPlane (A := E2) y₀ (φ.symm w)) (f := Prod.snd) w hw contDiffAt_snd) rfl hi
  refine h2.congr ?_
  filter_upwards [(s1.continuousAt.comp (continuousAt_snd (p := (x₀, z)))).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀)] with w hw
  exact congrArg (F w.1) (ofPlane_toPlane (A := E2) hw)

end Disc

/-! ## 2. The coordinates on a neck which is glued at the starting point -/

section Glued

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {β' : ℝ → ℝ}

/-- **A family of maps on necks of positive radius.** Let `a'` be sc-smooth with `0 < |a'(x₀)| < 1/2`, and let `v^x`, `v^y` be sc-smooth near `x₀` and the points `|c(a'(x₀))| < |z| ≤ 1`, with
`v^y(s, t) = v^x(R - s, ϑ - t)`. Then there is an sc-smooth `h'` with values in `H^{3,δ}` such that `v^x`, `v^y` are the element with the coordinates `(a', 0, h')`. -/
theorem exists_gluedNode (hβ' : IsCutoff β') {O : Set (X 0)} {x₀ : X 0} (hO : IsOpen O) (hx₀ : x₀ ∈ O) {a' : X 0 → ℂ} (ha : IsScSmooth (F := ScBanach.const ℂ) O a')
    (h1 : a' x₀ ≠ 0) (h2 : ‖a' x₀‖ < 1 / 2) {vx vy : X 0 → ℂ → Tgt N}
    (hv : ∀ x ∈ O, a' x ≠ 0 → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (a' x) → vy x (expPolar p) = vx x (expPolar (glLength (a' x) - p.1, glTwist (a' x) - p.2)))
    (hx : ∀ z : ℂ, ‖gluingConst (a' x₀)‖ < ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono vx x₀ z) (hy : ∀ z : ℂ, ‖gluingConst (a' x₀)‖ < ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono vy x₀ z) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ h' : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O₁ h' ∧ ∀ x ∈ O₁, a' x ≠ 0 ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < glLength (a' x) →
      vx x (expPolar p) = nodeLow β' (a' x) 0 (h' x) p ∧ vy x (expPolar p) = nodeUp β' (a' x) 0 (h' x) p := by
  have ca := continuousAt_of_isScSmooth hO hx₀ ha
  have hR := Neck.four_lt_glLength h1 h2
  set R₀ := glLength (a' x₀) with hR₀
  have cR : ContinuousAt (fun x => glLength (a' x)) x₀ := (continuousAt_glLength h1).comp ca
  have hS : ∀ z : ℂ, Real.exp (-2 * Real.pi * (R₀ / 2 + 3 / 2)) ≤ ‖z‖ → ‖gluingConst (a' x₀)‖ < ‖z‖ := fun z hz => by
    refine lt_of_lt_of_le ?_ hz
    rw [gluingConst_eq h1, General.norm_expPolar', Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  have hQ : ContDiff ℝ ∞ fun _ : ℝ × (ℝ × ℝ) => (0 : Tgt N) := contDiff_const
  obtain ⟨O₂, hO₂, hx₂, hs₂, g, hg, hgv⟩ := exists_collarData (S := R₀ / 2 + 3 / 2) (by linarith) (fun z a b => hx z (hS z a) b) (fun z a b => hy z (hS z a) b) hO hx₀
    (θ := fun _ => (0 : ℝ)) (isScSmooth_const_val (isScDomain_open hO) (0 : ℝ)) hQ hQ (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hO₂.eventually_mem hx₂).and ((ca.eventually_ne h1).and
    (cR.eventually (Ioo_mem_nhds (show R₀ - 1 < glLength (a' x₀) by linarith) (show glLength (a' x₀) < R₀ + 1 by linarith)))))
  have k : O₁ ⊆ O₂ := fun x hx => (hO₁s hx).1
  refine ⟨O₁, hO₁, hx₁, k.trans hs₂, g, IsScSmooth.of_subset (isScDomain_open hO₁) k hg, fun x hx => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hO₁s hx
  have hgx := hgv x e1
  simp only [zero_add] at hgx
  have key : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < glLength (a' x) → vx x (expPolar p) = nodeZ β' (a' x) 0 (g x) p := fun p hp hp' => by
    rw [nodeZ_eq hβ', zero_add]
    have c1 : β' (p.1 - glLength (a' x) / 2) • valP (g x) (upP p) = β' (p.1 - glLength (a' x) / 2) • vx x (expPolar p) := by
      rcases le_total p.1 (glLength (a' x) / 2 + 1) with h | h
      · rw [(hgx p hp (by linarith)).1]
      · rw [hβ'.zero_of_ge (by linarith), zero_smul, zero_smul]
    have c2 : β' (-(p.1 - glLength (a' x) / 2)) • valN (g x) (dnP (glLength (a' x) - p.1, glTwist (a' x) - p.2)) =
        β' (-(p.1 - glLength (a' x) / 2)) • vx x (expPolar p) := by
      rcases le_total (glLength (a' x) / 2 - 1) p.1 with h | h
      · rw [← (hgx (glLength (a' x) - p.1, glTwist (a' x) - p.2) (by simp only; linarith) (by simp only; linarith)).2,
          hv x (hs₂ e1) e2 _ (by simp only; linarith) (by simp only; linarith)]
        simp only [sub_sub_cancel]
      · rw [hβ'.zero_of_ge (by linarith), zero_smul, zero_smul]
    rw [c1, c2, ← add_smul, add_comm, hβ'.symm, one_smul]
  refine ⟨e2, fun p hp hp' => ⟨by rw [nodeLow, if_neg e2]; exact key p hp hp', ?_⟩⟩
  rw [nodeUp, if_neg e2]
  rcases hp.eq_or_lt with h | h
  · rw [nodeZ_eq hβ', zero_add, hβ'.zero_of_ge (by simp only; linarith), hβ'.one_of_le _ (by simp only; linarith), zero_smul, one_smul, zero_add]
    simp only [sub_sub_cancel]
    exact (hgx p hp (by linarith)).2
  · rw [hv x (hs₂ e1) e2 p h hp']
    exact key _ (by simp only; linarith) (by simp only; linarith)

lemma tShift_zero (v : Tgt N) : tShift 0 v = v := Prod.ext (add_zero _) rfl

lemma nodeZ_tShift {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (s : ℝ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : tShift s (nodeZ β a b h p) = nodeZ β a (tShift s b) h p := by
  rw [nodeZ_eq hβ, nodeZ_eq hβ, tShift_add_right]

lemma nodeLow_tShift {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (s : ℝ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) :
    nodeLow β a (tShift s b) h p = tShift s (nodeLow β a b h p) := by
  by_cases h0 : a = 0
  · rw [nodeLow, nodeLow, if_pos h0, if_pos h0, nodeX, nodeX, tShift_add_right]
  · rw [nodeLow, nodeLow, if_neg h0, if_neg h0, nodeZ_tShift hβ]

lemma nodeUp_tShift {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) (s : ℝ) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) :
    nodeUp β a (tShift s b) h p = tShift s (nodeUp β a b h p) := by
  by_cases h0 : a = 0
  · rw [nodeUp, nodeUp, if_pos h0, if_pos h0, nodeY, nodeY, tShift_add_right]
  · rw [nodeUp, nodeUp, if_neg h0, if_neg h0, nodeZ_tShift hβ]

/-- The new map near a node depends only on the values on the discs. -/
lemma NodeData.IsNewMap.congr {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : NodeData N δ h0 hmono X W} {β : ℝ → ℝ} {S₁ : ℝ} {x : X 0} {vx vy vx' vy' : ℝ × ℝ → Tgt N}
    (h : d.IsNewMap β S₁ x vx vy) (hS : 0 ≤ S₁) (ex : ∀ p : ℝ × ℝ, 0 ≤ p.1 → vx' p = vx p) (ey : ∀ p : ℝ × ℝ, 0 ≤ p.1 → vy' p = vy p) : d.IsNewMap β S₁ x vx' vy' where
  neck hz p h1 h2 := (ex p (hS.trans h1)).trans (h.neck hz p h1 h2)
  glued hz p h1 h2 := (ey p h1.le).trans ((h.glued hz p h1 h2).trans (ex _ (by simp only; linarith)).symm)
  neckX hz p h1 := (ex p (hS.trans h1)).trans (h.neckX hz p h1)
  neckY hz p h1 := (ey p (hS.trans h1)).trans (h.neckY hz p h1)

end Glued

/-! ## 3. The glued maps on the discs of a node, also for `r` with negative entries -/

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

section Read

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : (GSp δ hB N) 0) {c : I} (y : nodalPts (Y c)) (hy : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct)

lemma norm_expPolar_le {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ‖expPolar p‖ ≤ 1 := by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]

/-- The shifted map on the disc of `y`. -/
theorem shiftedMap_nodeX {p : ℝ × ℝ} (hp : 0 ≤ p.1) : shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ =
    nodeX (tShift (gluedShift x.1 (flo hB ⟨c, y.1⟩)) (mapOf δ 𝔅 L hB x.2.2 ⟨c, y.1⟩)) (nodeH 𝔅 L hB (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) hy x.2.2) p := by
  rw [shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 y hp hB), flo_pt 𝔅 y (norm_expPolar_le hp) hB, ← polar_chart 𝔅 y p hB, mapOf_nodeX 𝔅 L (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) hy x.2.2 hp]
  exact Prod.ext (by simp only [tShift, nodeX, Prod.fst_add]; ring) rfl

/-- The shifted map on the disc of the partner of `y`. -/
theorem shiftedMap_nodeY {p : ℝ × ℝ} (hp : 0 ≤ p.1) : shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩ =
    nodeY (tShift (gluedShift x.1 (flo hB ⟨c, y.1⟩)) (mapOf δ 𝔅 L hB x.2.2 ⟨c, y.1⟩)) (nodeH 𝔅 L hB (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) hy x.2.2) p := by
  have hn : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩
  have hfl : flo hB ⟨c, (partner y).1⟩ = flo hB ⟨c, y.1⟩ := Fin.ext (notMem_punct_of_node hB hn hy).2.symm
  rw [shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 _ hp hB), flo_pt 𝔅 _ (norm_expPolar_le hp) hB, hfl, ← polar_chart 𝔅 _ p hB, mapOf_nodeY 𝔅 L hn hy x.2.2 hp]
  exact Prod.ext (by simp only [tShift, nodeY, Prod.fst_add]; ring) rfl

end Read

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

/-- **The glued map `w_p` on the discs of a node inside a floor** has the coordinates `(a_e, s_i ∗ b, h)`; this holds also if some entries of `r` are negative. -/
theorem isNodeRead_gval (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (hp : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {c : I} (y : nodalPts (Y c))
    (hy : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    IsNodeRead (𝒟 := (𝓕.S.G c).𝒟) (c := 𝓕.T.plumb (𝓕.parO p) c) β y (glPar p.1 s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩))
      (tShift (gluedShift p.1.1 (flo hB ⟨c, y.1⟩)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, y.1⟩)) (nodeH 𝓕.𝔅 L hB (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) hy p.1.2.2) (𝓕.gval L β p c) := by
  set a := glPar p.1 s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) with ha
  have hX := fun (q : ℝ × ℝ) (hq : 0 ≤ q.1) => shiftedMap_nodeX 𝓕.𝔅 L p.1 y hy hq
  have hY := fun (q : ℝ × ℝ) (hq : 0 ≤ q.1) => shiftedMap_nodeY 𝓕.𝔅 L p.1 y hy hq
  have hat : ∀ z : nodalPts (Y c), (𝓕.T.plumb (𝓕.parO p) c).at' z = gluingConst (glPar p.1 s((⟨c, z.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner z).1⟩)) := fun z => by
    rw [← gluePar_eq hp hO]; exact hp.at_eq c z
  have ha' : a = glPar p.1 s((⟨c, (partner y).1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner (partner y)).1⟩) := by
    rw [partner_partner]; exact ha.trans (congrArg (glPar p.1) Sym2.eq_swap)
  simp only [𝓕.discs] at hX hY
  intro q hq hq'
  by_cases h0 : a = 0
  · have core : ∀ z : nodalPts (Y c), (𝓕.T.plumb (𝓕.parO p) c).at' z = 0 → 𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ ((𝓕.S.G c).𝒟.pt z (expPolar q))) =
        shiftedMap 𝓕.𝔅 L p.1 ⟨c, (𝓕.S.G c).𝒟.pt z (expPolar q)⟩ := fun z hz =>
      vecGlue_core hβ fun z' h1 h2 => h1 (by
        rw [eq_of_mem (disk_subset_cdisk _ _ h2) (pt_mem_cdisk (norm_expPolar_le hq) (norm_expPolar_le hq))]; exact hz)
    rw [nodeLow, nodeUp, if_pos h0, if_pos h0, ← hX q hq, ← hY q hq]
    exact ⟨core y ((hat y).trans (by rw [← ha, h0, gluingConst_zero])), core (partner y) ((hat _).trans (by rw [← ha', h0, gluingConst_zero]))⟩
  · have h1 := hq' h0
    have h2 : 0 ≤ (glLength a - q.1, glTwist a - q.2).1 := by simp only; linarith
    have neck : ∀ z w : nodalPts (Y c), partner z = w → (𝓕.T.plumb (𝓕.parO p) c).at' z = gluingConst a → 𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ ((𝓕.S.G c).𝒟.pt z (expPolar q))) =
        β (q.1 - glLength a / 2) • shiftedMap 𝓕.𝔅 L p.1 ⟨c, (𝓕.S.G c).𝒟.pt z (expPolar q)⟩ +
          β (-(q.1 - glLength a / 2)) • shiftedMap 𝓕.𝔅 L p.1 ⟨c, (𝓕.S.G c).𝒟.pt w (expPolar (glLength a - q.1, glTwist a - q.2))⟩ := fun z w hw hz => hw ▸
      vecGlue_polar (U := fun y => shiftedMap 𝓕.𝔅 L p.1 ⟨c, y⟩) hβ hz h0 (hp.lt _) hq h1
    rw [nodeLow, nodeUp, if_neg h0, if_neg h0, nodeZ, nodeZ, ← hX q hq, ← hY _ h2, ← hX _ h2]
    refine ⟨neck y _ rfl ((hat y).trans (by rw [← ha])), (neck (partner y) y (partner_partner y) ((hat _).trans (by rw [← ha']))).trans ?_⟩
    simp only [sub_sub_cancel]
    rw [← hY q hq, add_comm]
    congr 2 <;> congr 1 <;> ring

/-! ## 4. The new map on the discs of a node inside a floor -/

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) {lam' : Fin (B'.top + 1) → ℝ}

/-- **The new gluing parameter** `a'(p)` at the nodal point `y` of the piece `e(c)` of the second building. -/
def nodePar (p : (𝓕.PSp N hB) 0) (c : I) (y : nodalPts (Y' (D.e c))) : ℂ := ((𝓕'.T.F (D.e c)).a (M.par p (D.e c))).1 (nodeOf y)

theorem isScSmooth_nodePar (c : I) (y : nodalPts (Y' (D.e c))) : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℂ) M.U fun p => M.nodePar p c y := by
  refine isScSmooth_of_contDiffOn (V := ℂ) M.isOpen_U fun m => ?_
  exact ((contDiff_apply ℝ ℂ (nodeOf y)).comp contDiff_fst).comp_contDiffOn (M.contDiffOn_par m (D.e c))

theorem plumb_at (p : (𝓕.PSp N hB) 0) (c : I) (y : nodalPts (Y' (D.e c))) :
    ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))).at' y = gluingConst (M.nodePar p c y) := M.tgtPar_at p c y

/-- **The new map is sc-smooth on the discs of the nodes**, in the coordinate of the disc, at the points of the core and of the closed necks. -/
theorem Heights.scAt_newVal_disc {M : MovedPoints D K' hP} (T : M.Heights lam') (hβ : IsCutoff β) {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {c : I} (y : nodalPts (Y' (D.e c))) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (hz2 : ‖(𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y‖ < ‖z‖) :
    ScAt (X := 𝓕.PSp N hB) w w0 wmono (fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z)) p₀ z := by
  refine scAt_symm (X := 𝓕.PSp N hB) ((𝓕'.S.G (D.e c)).𝒟.hol y) (mem_target hz1) (T.surfScAt_newVal hβ ?_ ?_)
  · exact (mem_dom_iff (pt_mem_cdisk hz1 hz1)).2 fun _ => hz2.trans_eq (congrArg norm (chart_pt hz1)).symm
  · obtain ⟨q, rfl⟩ := General.exists_expPolar hz
    have hq : 0 ≤ q.1 := by
      rw [General.norm_expPolar', Real.exp_le_one_iff] at hz1
      nlinarith [Real.pi_pos]
    rintro (h | h)
    · have h1 := pt_notMem_punct 𝓕'.𝔅 y hq hB'
      rw [𝓕'.discs] at h1
      exact h1 h
    · have h1 : (𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q) ∈ nodalPts (Y' (D.e c)) := mem_nodalPts_sigma.1 h
      have h2 : y = ⟨_, h1⟩ := eq_of_mem (𝒟 := (𝓕'.S.G (D.e c)).𝒟) (pt_mem_cdisk hz1 hz1) (self_mem_cdisk ⟨_, h1⟩ zero_le_one)
      have h3 := congrArg ((𝓕'.S.G (D.e c)).𝒟.chart y) (congrArg Subtype.val h2)
      exact hz ((chart_pt hz1).symm.trans (h3.symm.trans ((𝓕'.S.G (D.e c)).𝒟.zero y)))

theorem nodePar_start (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O) (c : I) (y : nodalPts (Y' (D.e c))) :
    M.nodePar p₀ c y = glPar p₀'.1 s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) := by
  have h1 : M.nodePar p₀ c y = (𝓕'.famPar p₀' (D.e c)).1 (nodeOf y) := by
    rw [nodePar, M.par_start hO]
    exact congrArg (fun q : (𝓕'.T.F (D.e c)).Param => q.1 (nodeOf y)) (optO_val _ (hO' (D.e c)))
  have h2 : (𝓕'.famPar p₀' (D.e c)).1 (nodeOf y) = glPar p₀'.1 (Sym2.map (Sigma.mk (D.e c)) (nodeOf y).1) := rfl
  rw [h1, h2, nodeOf_eq]; rfl

theorem plumb_start (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) (y : nodalPts (Y' (D.e c))) :
    (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = gluingConst (M.nodePar p₀ c y) := by
  rw [← M.par_start hO]; rfl

/-- The new map has equal values at points of one floor with the same image in `S'_{a'}`. -/
theorem newVal_congr {p : (𝓕.PSp N hB) 0} {c : I} {y₁ y₂ : (Y' (D.e c)).S} (hf : flo hB' ⟨D.e c, y₁⟩ = flo hB' ⟨D.e c, y₂⟩)
    (h : (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) y₁ = (𝓕'.S.G (D.e c)).𝒟.proj _ y₂) :
    M.newVal lam' p c y₁ = M.newVal lam' p c y₂ := by
  have h2 : M.oldVal p c y₁ = M.oldVal p c y₂ := congrArg (fun ζ => 𝓕.gval L β p c ((D.g c).inv (D.tau K' (p, M.x p) c) ζ)) h
  change tShift (-M.lev lam' p (flo hB' ⟨D.e c, y₁⟩)) (M.oldVal p c y₁) = tShift (-M.lev lam' p (flo hB' ⟨D.e c, y₂⟩)) (M.oldVal p c y₂)
  rw [hf, h2]

theorem newVal_eq' {p : (𝓕.PSp N hB) 0} {c : I} {y₁ : (Y' (D.e c)).S} {i : Fin (B.top + 1)} {j : Fin (B'.top + 1)} (hf : flo hB' ⟨D.e c, y₁⟩ = j) :
    M.newVal lam' p c y₁ = tShift (-M.sh lam' p i j) (tShift (-gluedShift p.1.1 i) (M.oldVal p c y₁)) := by
  subst hf
  change tShift (-M.lev lam' p (flo hB' ⟨D.e c, y₁⟩)) (M.oldVal p c y₁) = _
  rw [tShift_tShift, sh]; congr 1; ring

/-- On the neck of a node inside a floor the new map has equal values at identified points. -/
theorem newVal_partner {p : (𝓕.PSp N hB) 0} {c : I} (y : nodalPts (Y' (D.e c))) (hy : (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct) (ha : M.nodePar p c y ≠ 0) {q : ℝ × ℝ} (hq : 0 < q.1)
    (hq' : q.1 < glLength (M.nodePar p c y)) : M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) =
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar (glLength (M.nodePar p c y) - q.1, glTwist (M.nodePar p c y) - q.2))) := by
  set a := M.nodePar p c y
  have hpi := Real.pi_pos
  have e0 := M.plumb_at p c y
  have hc : gluingConst a ≠ 0 := fun h => ha (gluingConst_eq_zero_iff.1 h)
  have e2 : expPolar (glLength a - q.1, glTwist a - q.2) = gluingConst a / expPolar q := by
    rw [gluingConst_eq ha]; exact expPolar_sub (glLength a, glTwist a) q
  have hz1 : ‖expPolar (glLength a - q.1, glTwist a - q.2)‖ < 1 := by rw [General.norm_expPolar', Real.exp_lt_one_iff]; nlinarith
  obtain ⟨-, e3⟩ := proj_pt_partner (𝒟 := (𝓕'.S.G (D.e c)).𝒟) (c := (𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) (x := y) (z := expPolar (glLength a - q.1, glTwist a - q.2))
    (by rw [e0]; exact hc) hz1 (by rw [e0, gluingConst_eq ha, General.norm_expPolar', General.norm_expPolar', Real.exp_lt_exp]; simp only; nlinarith)
  have e4 : ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))).at' y / expPolar (glLength a - q.1, glTwist a - q.2) = expPolar q := by
    rw [e0, e2, div_div_cancel₀ hc]
  have e5 : (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar (glLength a - q.1, glTwist a - q.2))) =
      (𝓕'.S.G (D.e c)).𝒟.proj _ ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) := e3.trans (congrArg (fun z => (𝓕'.S.G (D.e c)).𝒟.proj _ ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z)) e4)
  have hn : s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) ∈ (NodedSurface.sigma Y').nodes := mem_nodes_sigma.2 ⟨D.e c, y, rfl, rfl⟩
  have f1 := flo_pt 𝓕'.𝔅 (partner y) (norm_expPolar_le hq.le) hB'
  have f2 := flo_pt 𝓕'.𝔅 y hz1.le hB'
  rw [𝓕'.discs] at f1 f2
  have f3 : flo hB' ⟨D.e c, (partner y).1⟩ = flo hB' ⟨D.e c, y.1⟩ := Fin.ext (notMem_punct_of_node hB' hn hy).2.symm
  exact M.newVal_congr (f1.trans (f3.trans f2.symm)) e5.symm

variable {M}

/-- The case of a node of the second building which is glued at the starting point. -/
theorem Heights.exists_nodeCoord_glued (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') {c : I} (y : nodalPts (Y' (D.e c)))
    (hy : (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct) (h1 : M.nodePar p₀ c y ≠ 0) (h2 : ‖M.nodePar p₀ c y‖ < 1 / 2) {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → (nvSc N w w0 wmono) 0, IsScSmooth O v ∧ (∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 →
      (M.nodePar p c y ≠ 0 → q.1 < glLength (M.nodePar p c y)) →
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = nodeLow β' (M.nodePar p c y) (v p).1 (v p).2 q ∧
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) = nodeUp β' (M.nodePar p c y) (v p).1 (v p).2 q) ∧
      ∀ p ∈ O, M.nodePar p c y = 0 → M.newVal lam' p c y.1 = (v p).1 ∧ M.newVal lam' p c (partner y).1 = (v p).1 := by
  have hO := M.param p₀ M.mem_U
  have hd := isScDomain_open (X := 𝓕.PSp N hB) T.isOpen_W
  have hz0 : ∀ z : ℂ, ‖gluingConst (M.nodePar p₀ c y)‖ < ‖z‖ → z ≠ 0 := fun z hz h => absurd hz (not_lt.2 (by rw [h, norm_zero]; exact norm_nonneg _))
  obtain ⟨O, hO₁, hp₁, hs, h', hh', hv⟩ := exists_gluedNode (X := 𝓕.PSp N hB) (δ := w) (h0 := w0) (hmono := wmono) hβ' T.isOpen_W T.mem_W (a' := fun p => M.nodePar p c y)
    (IsScSmooth.of_subset hd T.sub (M.isScSmooth_nodePar c y)) h1 h2 (vx := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z))
    (vy := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z)) (fun p _ ha q hq hq' => M.newVal_partner y hy ha hq hq')
    (fun z hz hz1 => T.scAt_newVal_disc hβ y (hz0 z hz) hz1 (by rw [M.plumb_start hO]; exact hz))
    (fun z hz hz1 => T.scAt_newVal_disc hβ (partner y) (hz0 z hz) hz1 (by
      refine lt_of_eq_of_lt (congrArg norm ((PlumbingPar.at_partner (X := Y' (D.e c)) _ y).trans (M.plumb_start hO c y))) hz))
  exact ⟨O, hO₁, hp₁, hs, fun p => (0, h' p), IsScSmooth.scPair (isScDomain_open hO₁) (isScSmooth_const_val (isScDomain_open hO₁) (0 : Tgt N)) hh', fun p hp q hq hq' =>
    (hv p hp).2 q hq (hq' (hv p hp).1), fun p hp h0 => absurd h0 (hv p hp).1⟩

/-- **The new map at the nodal points themselves**: for `p` near `p₀` with `a'(p) = 0` its value at the two points of the node is `(-σ(p)) ∗ b(p)`, `b` the value at the node `x` of the first building. -/
theorem Heights.eventually_newVal_node (T : M.Heights lam') (hβ : IsCutoff β) {c : I} (y : nodalPts (Y' (D.e c))) {x : nodalPts (Y c)}
    (k1 : NeckFactorAt (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c) (M.theta p₀ c) y x)
    (k2 : NeckFactorAt (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 id (fun w => (D.tgtPar c w).toPlumbing) (fun w => (D.srcPar c w).toPlumbing) (D.psi c) (M.theta p₀ c) (partner y) (partner x))
    (hy : (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct) (hxp : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    ∀ᶠ p in 𝓝 p₀, M.nodePar p c y = 0 →
      M.newVal lam' p c y.1 = tShift (-M.sh lam' p (flo hB ⟨c, x.1⟩) (flo hB' ⟨D.e c, y.1⟩)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, x.1⟩) ∧
      M.newVal lam' p c (partner y).1 = tShift (-M.sh lam' p (flo hB ⟨c, x.1⟩) (flo hB' ⟨D.e c, y.1⟩)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, x.1⟩) := by
  have H := M.neckFamily (M.param p₀ M.mem_U) k1 k2 (a := fun p => (𝓕.famPar p c).1 (nodeOf x)) (K := univ) T.sub fun p _ _ => rfl
  obtain ⟨Ax, Ay, U, ρ, hρ, -, -, -, -, -, hN⟩ := exists_isNeckForm H.neck H.neck_partner H.cont H.cont' H.dense
  have hn := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
  have hn' : s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) ∈ (NodedSurface.sigma Y').nodes := mem_nodes_sigma.2 ⟨D.e c, y, rfl, rfl⟩
  have hxp' := (notMem_punct_of_node hB hn hxp).1
  have hfx : flo hB ⟨c, (partner x).1⟩ = flo hB ⟨c, x.1⟩ := Fin.ext (notMem_punct_of_node hB hn hxp).2.symm
  have hfy : flo hB' ⟨D.e c, (partner y).1⟩ = flo hB' ⟨D.e c, y.1⟩ := Fin.ext (notMem_punct_of_node hB' hn' hy).2.symm
  filter_upwards [H.cont_τ.eventually hN, T.isOpen_W.mem_nhds T.mem_W] with p hF hpW h0
  have hpU := T.sub hpW
  have hc' : ((D.tgtPar c (M.theta p c)).toPlumbing).at' y = 0 := (M.tgtPar_at p c y).trans ((congrArg gluingConst h0).trans gluingConst_zero)
  have hc : ((D.srcPar c (M.theta p c)).toPlumbing).at' x = 0 := hF.par.trans ((congrArg (· * _) hc').trans (zero_mul _))
  have hcp : ((D.srcPar c (M.theta p c)).toPlumbing).at' (partner x) = 0 := (PlumbingPar.at_partner _ x).trans hc
  have hl := (hF.left 0 (by rw [norm_zero]; exact hρ) fun h => absurd hc' h).2.2.2
  have hr := (hF.right 0 (by rw [norm_zero]; exact hρ) fun h => absurd hc' h).2.2.2
  have pz : ∀ (z : nodalPts (Y c)) (u : ℂ), (𝓕.S.G c).𝒟.pt z (0 * u) = z.1 := fun z u => (congrArg _ (zero_mul u)).trans (General.SmallDiskStructure.pt_zero z)
  have pz' : ∀ z : nodalPts (Y' (D.e c)), (𝓕'.S.G (D.e c)).𝒟.pt z 0 = z.1 := fun z => General.SmallDiskStructure.pt_zero z
  replace hl := (congrArg (fun q => D.psi c (M.theta p c) ((𝓕'.S.G (D.e c)).𝒟.proj _ q)) (pz' y)).symm.trans (hl.trans (congrArg ((𝓕.S.G c).𝒟.proj _) (pz x _)))
  replace hr := (congrArg (fun q => D.psi c (M.theta p c) ((𝓕'.S.G (D.e c)).𝒟.proj _ q)) (pz' (partner y))).symm.trans (hr.trans (congrArg ((𝓕.S.G c).𝒟.proj _) (pz (partner x) _)))
  -- the value of the glued map at a nodal point with parameter `0`
  have val : ∀ z : nodalPts (Y c), ((D.srcPar c (M.theta p c)).toPlumbing).at' z = 0 → (⟨c, z.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ z.1) = tShift (gluedShift p.1.1 (flo hB ⟨c, z.1⟩)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, z.1⟩) := fun z hz hzp =>
    (vecGlue_core hβ fun z' h1 h2 => h1 (by
      rw [eq_of_mem (disk_subset_cdisk _ _ h2) (self_mem_cdisk z zero_le_one)]; exact hz)).trans (shiftedMap_apply 𝓕.𝔅 L p.1 hzp)
  have v1 := M.newVal_eq lam' (p := p) (c := c) (y := y.1) ((congrArg (𝓕.gval L β p c) hl).trans (val x hc hxp))
  have v2 := M.newVal_eq lam' (p := p) (c := c) (y := (partner y).1) ((congrArg (𝓕.gval L β p c) hr).trans (val (partner x) hcp hxp'))
  rw [hfx, hfy, mapOf_node 𝓕.𝔅 L hn hxp] at v2
  exact ⟨v1, v2⟩

/-- The case of a node of the second building with parameter `0` at the starting point (12.1, Step 3). -/
theorem Heights.exists_nodeCoord_open (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') {c : I} (y : nodalPts (Y' (D.e c)))
    (hy : (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct) (h1 : M.nodePar p₀ c y = 0) :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0, IsScSmooth O v ∧
      (∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → (M.nodePar p c y ≠ 0 → q.1 < glLength (M.nodePar p c y)) →
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = nodeLow β' (M.nodePar p c y) (v p).1 (v p).2 q ∧
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) = nodeUp β' (M.nodePar p c y) (v p).1 (v p).2 q) ∧
      ∀ p ∈ O, M.nodePar p c y = 0 → M.newVal lam' p c y.1 = (v p).1 ∧ M.newVal lam' p c (partner y).1 = (v p).1 := by
  have hO := M.param p₀ M.mem_U
  have hd := isScDomain_open (X := 𝓕.PSp N hB) T.isOpen_W
  have hy0 : (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)).at' y = 0 := (M.plumb_start hO c y).trans (by rw [h1, gluingConst_zero])
  obtain ⟨x, k1, k2, hx, k3, k4⟩ := M.exists_neck hO hy0
  have dx := (nodal_mem_dom_iff (𝒟 := (𝓕.S.G c).𝒟) (c := 𝓕.T.plumb (𝓕.parO p₀) c) x).2 hx
  have dy := (nodal_mem_dom_iff (𝒟 := (𝓕'.S.G (D.e c)).𝒟) (c := 𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) y).2 hy0
  have hxp : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun h => hy ((S.punct c _ dx _ _ dy k3).2 h)
  have hfl := S.floor c _ dx _ _ dy k3
  have hn := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
  -- the data
  have hp1 : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB N) T.W fun p => p.1 :=
    IsScSmooth.of_subset hd (subset_univ _) ((ScBanach.fstOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _))
  have hpv := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_gV (δ := δ) (hB := hB) (N := N)) hp1 (mapsTo_univ _ _)
  let a : (𝓕.PSp N hB) 0 → ℂ := fun p => (𝓕.famPar p c).1 (nodeOf x)
  have haS : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℂ) T.W a := isScSmooth_contDiff_comp hd (isScSmooth_glPar_piece hd hp1 (fun p hp => M.glue p (T.sub hp)) c)
    (g := fun q : (Y c).nodes → ℂ => q (nodeOf x)) (contDiff_apply _ _ _)
  have ha : ∀ p, a p = glPar p.1 s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) := fun p => by
    have h5 : a p = glPar p.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) := rfl
    rw [h5, nodeOf_eq]; rfl
  have ha0 : a p₀ = 0 := by
    refine gluingConst_eq_zero_iff.1 (Eq.trans ?_ hx)
    rw [ha, ← (M.glue p₀ M.mem_U).at_eq c x, gluePar_eq (M.glue p₀ M.mem_U) hO]
    rfl
  let b : (𝓕.PSp N hB) 0 → Tgt N := fun p => mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, x.1⟩
  let h : (𝓕.PSp N hB) 0 → (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0 := fun p => nodeH 𝓕.𝔅 L hB hn hxp p.1.2.2
  have hbS : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (Tgt N)) T.W b := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_mapOf 𝓕.𝔅 L hB hxp) hpv (mapsTo_univ _ _)
  have hhS : IsScSmooth (E := 𝓕.PSp N hB) T.W h := IsScSmooth.comp hd (isScDomain_univ _) (isScSmooth_nodeH 𝓕.𝔅 L hB hn hxp) hpv (mapsTo_univ _ _)
  have hθ : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (D.WSp c)) T.W fun p => M.theta p c :=
    IsScSmooth.of_subset hd T.sub (isScSmooth_of_contDiffOn M.isOpen_U fun m => M.contDiffOn_theta m c)
  have hσ := T.isScSmooth_sh (i := flo hB ⟨c, x.1⟩) (j := flo hB' ⟨D.e c, y.1⟩) hfl.symm
  obtain ⟨d, e1, e2, e3, e4, e5, hds, T₁, O₁, hO₁, hp₁, hs₁, key⟩ := (M.neckFamily hO k1 k2 (a := a) (K := univ) T.sub fun p _ _ => rfl).exists_nodeData T.isOpen_W T.mem_W
    haS hbS hhS hθ hσ ha0 β
  have hd₁ := isScDomain_open (X := 𝓕.PSp N hB) hO₁
  have hds₁ : d.SmoothAt O₁ p₀ := ⟨hO₁, hp₁, IsScSmooth.of_subset hd₁ hs₁ hds.a, IsScSmooth.of_subset hd₁ hs₁ hds.b, IsScSmooth.of_subset hd₁ hs₁ hds.h,
    IsScSmooth.of_subset hd₁ hs₁ hds.θ, IsScSmooth.of_subset hd₁ hs₁ hds.σ, hds.Ax, hds.Ay, hds.U, hds.U_zero, hds.a_zero⟩
  have hap : ∀ p ∈ O₁, d.a' p = M.nodePar p c y := fun p hp => gluingConst_inj ((key p hp).1.symm.trans (M.tgtPar_at p c y))
  -- the new map in the discs is the new map of the data
  set T₀ : ℝ := max T₁ 0
  have hnew : ∀ p ∈ O₁, d.IsNewMap β T₀ p (fun q => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q))) fun q => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) := fun p hp => by
    have hr := isNodeRead_gval (L := L) hβ (M.glue p (T.sub (hs₁ hp))) (M.param p (T.sub (hs₁ hp))) x hxp
    have hk := (key p hp).2 (fun ζ => tShift (-gluedShift p.1.1 (flo hB ⟨c, x.1⟩)) (𝓕.gval L β p c ζ)) fun q hq hq' => by
      rw [e1, ha p] at hq'
      obtain ⟨r1, r2⟩ := hr q hq hq'
      rw [e1, e2, e3, ha p]
      refine ⟨(congrArg (tShift _) r1).trans ?_, (congrArg (tShift _) r2).trans ?_⟩
      · rw [nodeLow_tShift hβ, tShift_tShift, neg_add_cancel, tShift_zero]
      · rw [nodeUp_tShift hβ, tShift_tShift, neg_add_cancel, tShift_zero]
    refine (hk.mono (le_max_left _ _)).congr (le_max_right _ _) (fun q hq => ?_) fun q hq => ?_
    · have f2 := flo_pt 𝓕'.𝔅 y (norm_expPolar_le hq) hB'
      rw [𝓕'.discs] at f2
      exact M.newVal_eq' f2
    · have f2 := flo_pt 𝓕'.𝔅 (partner y) (norm_expPolar_le hq) hB'
      rw [𝓕'.discs] at f2
      exact M.newVal_eq' (f2.trans (Fin.ext (notMem_punct_of_node hB' (mem_nodes_sigma.2 ⟨D.e c, y, rfl, rfl⟩) hy).2.symm))
  have hz0 : ∀ z : ℂ, z ≠ 0 → ‖(0 : ℂ)‖ < ‖z‖ := fun z hz => by rw [norm_zero]; exact norm_pos_iff.2 hz
  obtain ⟨O₂, hO₂, hp₂, hs₂, -, hb', -, h', hh', hv⟩ := exists_nodeTransition d hβ hβ' (δ.wt_lt none) hds₁ (vx := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y z))
    (vy := fun p z => M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) z)) T₀ hnew
    (fun z hz hz1 => T.scAt_newVal_disc hβ y hz hz1 (by rw [hy0]; exact hz0 z hz))
    (fun z hz hz1 => T.scAt_newVal_disc hβ (partner y) hz hz1 (by
      refine lt_of_eq_of_lt (congrArg norm ((PlumbingPar.at_partner (X := Y' (D.e c)) _ y).trans hy0)) (hz0 z hz)))
  obtain ⟨O₃, hO₃s, hO₃, hp₃⟩ := _root_.mem_nhds_iff.1 (T.eventually_newVal_node hβ y k1 k2 hy hxp)
  have hd₃ := isScDomain_open (X := 𝓕.PSp N hB) (hO₂.inter hO₃)
  refine ⟨O₂ ∩ O₃, hO₂.inter hO₃, ⟨hp₂, hp₃⟩, inter_subset_left.trans (hs₂.trans hs₁), fun p => (d.b' p, h' p), (IsScSmooth.of_subset hd₃ inter_subset_left hb').scPair hd₃ (IsScSmooth.of_subset hd₃ inter_subset_left hh'),
    fun p hp q hq hq' => ?_, fun p hp h0 => ?_⟩
  · have h5 := hv p hp.1 q hq
    rw [hap p (hs₂ hp.1)] at h5
    exact h5 hq'
  · have h5 := hO₃s hp.2 h0
    have h6 : d.b' p = tShift (-M.sh lam' p (flo hB ⟨c, x.1⟩) (flo hB' ⟨D.e c, y.1⟩)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, x.1⟩) := by
      rw [NodeData.b', e2, e5]
    exact ⟨h5.1.trans h6.symm, h5.2.trans h6.symm⟩

/-- **The new map near a node inside a floor** (12.1, Step 3). Let `y` be a nodal point of the second building which is not a puncture. Near `p₀` there is an sc-smooth function `v = (b', h')` with
values in the space of the node such that, with the new gluing parameter `a'(p)` at `y`, the new map on the two discs is the element with the coordinates `(a', b', h')`: it is `b' + h'` for
`a' = 0` and the interpolation of the two halves on the neck for `a' ≠ 0`; for `a' = 0` the value at the two nodal points is `b'`. The neighbourhood is open in the full space, also for `r` with negative entries. -/
theorem Heights.exists_nodeCoord (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') (hp' : GlueReg p₀'.1) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O) {c : I} (y : nodalPts (Y' (D.e c)))
    (hy : (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct) :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0, IsScSmooth O v ∧
      (∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → (M.nodePar p c y ≠ 0 → q.1 < glLength (M.nodePar p c y)) →
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = nodeLow β' (M.nodePar p c y) (v p).1 (v p).2 q ∧
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) = nodeUp β' (M.nodePar p c y) (v p).1 (v p).2 q) ∧
      ∀ p ∈ O, M.nodePar p c y = 0 → M.newVal lam' p c y.1 = (v p).1 ∧ M.newVal lam' p c (partner y).1 = (v p).1 := by
  by_cases h1 : M.nodePar p₀ c y = 0
  · exact T.exists_nodeCoord_open hβ hβ' y hy h1
  · exact T.exists_nodeCoord_glued hβ hβ' y hy h1 (by rw [M.nodePar_start (M.param p₀ M.mem_U) hO']; exact hp'.lt _)

/-- The same for a nodal pair `e` of the second building, with its two points. -/
theorem Heights.exists_floorNodeCoord (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') (hp' : GlueReg p₀'.1) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O) (e : FloorNode B') :
    ∃ (c : I) (y : nodalPts (Y' (D.e c))), nodeL e = ⟨D.e c, y.1⟩ ∧ nodeR e = ⟨D.e c, (partner y).1⟩ ∧
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0, IsScSmooth O v ∧
      (∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → (M.nodePar p c y ≠ 0 → q.1 < glLength (M.nodePar p c y)) →
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) = nodeLow β' (M.nodePar p c y) (v p).1 (v p).2 q ∧
      M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt (partner y) (expPolar q)) = nodeUp β' (M.nodePar p c y) (v p).1 (v p).2 q) ∧
      ∀ p ∈ O, M.nodePar p c y = 0 → M.newVal lam' p c y.1 = (v p).1 ∧ M.newVal lam' p c (partner y).1 = (v p).1 := by
  obtain ⟨c', y, h1, h2⟩ := mem_nodes_sigma.1 (node_mem e)
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  exact ⟨c, y, h1, h2, T.exists_nodeCoord hβ hβ' hp' hO' y (h1 ▸ nodeL_notMem e)⟩

end MovedPoints

end BuildingFamily

end SFT
