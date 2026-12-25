import SFT.Building.TransitionNodes
import SFT.Building.PunctureTransition
import SFT.Building.BuildingLimitsGlue

/-!
# The transition between two charts: the new map near the free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1 (Step 3). The isomorphisms of the domains are those
of HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

* `frStd`: the standard map `(±T s + c, γ(±k t + m))` at a free puncture, in the outward coordinate `s ≥ 0` of its disc for both signs; `freeH`, **`mapOf_free`**: the map of the local model on
  the disc is `frStd + h`, `h ∈ H^{3,δ}(ℝ⁺ × S¹)` an sc-smooth function of the map; `extFr`, `extFr_spec`: extension by zero from the disc, with the cut-off `β(s)`.
* `lift_holo`, `read_holo`: lifts of isomorphisms of glued surfaces are holomorphic, and their form in holomorphic charts.
* **`PtGerm.exists_fixedRead`**: the inverses of the isomorphisms `φ_{o,x}` near a marked point `y_i` which does not move are `z ↦ f((o, x), z)` in the coordinates at `y_i` and `i`, with a smooth
  function `f` which is holomorphic in `z`, `f(·, 0) = 0`, `∂_z f ≠ 0`.
* **`Heights.exists_freeCoord`**: the new map on the disc of a free puncture of the second building is `(±T s + c', γ(±k t + m')) + h'`, with sc-smooth `c'`, `m'`, `h'`;
  `Heights.exists_freeCoord'`: the same with the loops and weights of the second building, if the orbits are equal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

local notation "S¹" => AddCircle (1 : ℝ)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. The coordinates at a free puncture -/

section FreeEnd

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma halfP_add (h h' : (posSc N δ h0 hmono) 0) (p : HalfP) : halfP (h + h') p = halfP h p + halfP h' p := by
  have h1 : posOp 0 (h + h') = posOp 0 h + posOp 0 h' := map_add _ _ _
  have h2 := valP_add_sc (posOp 0 h) (posOp 0 h') p
  rw [← h1] at h2
  exact h2

/-- The restriction of an element of `H^{3,δ}` of both half-cylinders to the positive one. -/
def resP (N : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : ScOperator (orbitSc N δ h0 hmono) (posSc N δ h0 hmono) := (fstSc _ _).comp (unswapSc N δ h0 hmono)

lemma halfP_resP (h : (orbitSc N δ h0 hmono) 0) (p : HalfP) : halfP (resP N δ h0 hmono 0 h) p = valP h p := rfl

variable {X : NodedSurface} {W : EndSystem X} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- **The restriction to the end at one point**, minus the value at the point. -/
theorem exists_freeRead (hφ : W.IsDisk φ x) (hx : x ∈ W.pts) {w : ℕ → ℝ} (h0 : 0 ≤ w 0) (hw : StrictMono w) (hwx : ∀ m, w m = W.w m x) (hℓ : 2 ≤ 3) :
    ∃ T : ScOperator (W.sp (Tgt N) 3 hℓ) (posSc N w h0 hw), ∀ h, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      halfP (T 0 h) (upP p) = W.ev (Tgt N) hℓ 0 (X.polar φ p) h - W.ev (Tgt N) hℓ 0 x h := by
  obtain ⟨T, hT⟩ := EndSystem.exists_resOp hφ isSide_pos (M := modP w h0 hw) two_le_three_add (crdE N) hℓ hx (fun m => le_rfl) fun m => (hwx m).le
  refine ⟨T, fun h p hp => ?_⟩
  have e : upP p = (⟨p.1, hp⟩, (p.2 : S¹)) := Prod.ext (clampP_of_nonneg hp) rfl
  refine Eq.trans ?_ (ofCrd_crdE _)
  refine congrArg ofCrd (funext fun i => ?_)
  rw [e]
  refine (hT 0 h i ⟨p.1, hp⟩ p.2).trans ?_
  simp only [one_mul]

/-- **Extension by zero from the end at one point**, with the cut-off `β(s)`. -/
theorem exists_freeExt (hφ : W.IsDisk φ x) (hx : x ∈ W.pts) {w : ℕ → ℝ} (h0 : 0 ≤ w 0) (hw : StrictMono w) (hwx : ∀ m, w m = W.w m x) (hℓ : 2 ≤ 3) :
    ∃ T : ScOperator (posSc N w h0 hw) (W.sp (Tgt N) 3 hℓ), ∀ h, (∀ p : ℝ × ℝ, 0 ≤ p.1 → W.ev (Tgt N) hℓ 0 (X.polar φ p) (T 0 h) = β₀ p.1 • halfP h (upP p)) ∧
      ∀ q, (q ∉ φ.symm '' closedBall 0 1 ∨ q = x) → W.ev (Tgt N) hℓ 0 q (T 0 h) = 0 := by
  obtain ⟨A⟩ := EndSystem.exists_endOps hφ hx (EndSystem.isCut_neckCut hx) isSide_pos (M := modP w h0 hw) two_le_three_add (crdE N) hℓ (fun m => rfl) hwx
  refine ⟨A.η, fun h => ⟨fun p hp => ?_, fun q hq => ?_⟩⟩
  · refine crd_ext fun i => (A.η_apply 0 _ p hp i).trans ?_
    rw [crd_smul, halfP, crd_ofCrd, neckCut_expPolar, show upP p = (⟨p.1, hp⟩, (p.2 : S¹)) from Prod.ext (clampP_of_nonneg hp) rfl]
    simp only [one_mul]
  · rcases hq with hq | rfl
    · exact A.η_zero 0 h q fun h => Or.inl (hφ.off hq h)
    · exact A.eta_center hφ 0 h

end FreeEnd

open SmallDiskStructure BuildingDisks NodedSurface

section Free

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

open Classical in
/-- `T` at a positive puncture and `-T` at a negative puncture. -/
def frPer (B : BuildingData H (NodedSurface.sigma Y)) (z : (NodedSurface.sigma Y).S) : ℝ := if z ∈ B.pos then perOf B z else -perOf B z

open Classical in
/-- `k` at a positive puncture and `-k` at a negative puncture. -/
def frCov (B : BuildingData H (NodedSurface.sigma Y)) (z : (NodedSurface.sigma Y).S) : ℤ := if z ∈ B.pos then (covOf B z : ℤ) else -(covOf B z : ℤ)

/-- The space `H^{3,δ}(ℝ⁺ × S¹, ℝ × ℝᴺ)` with the weights of the orbit at `z`. -/
abbrev frSc (N : ℕ) (δ : WeightSequence J) (B : BuildingData H (NodedSurface.sigma Y)) (z : (NodedSurface.sigma Y).S) : ScBanach :=
  posSc N (δ.wt (B.orbit z)) (δ.wt_pos _).le (δ.wt_mono _)

/-- The standard map at a free puncture `z`: `(±T s + c, γ(±k t + m))`. -/
def frStd (L : BaseLoops B N) (z : (NodedSurface.sigma Y).S) (n : ℝ × ℝ) (p : ℝ × ℝ) : Tgt N := stdEnd (loopR (L.emb ∘ L.γ z)) (frPer B z) (frCov B z) n.1 n.2 p

theorem frStd_eq (L : BaseLoops B N) (z : FreePunct B) (n : ℝ × ℝ) (p : ℝ × ℝ) :
    stdVal (PEnd.sgn (.inr (.inr z))) (perOf B z.1) (covOf B z.1) (L.emb ∘ L.γ z.1) n.1 n.2 p = frStd L z.1 n p := by
  by_cases h : z.1 ∈ B.pos
  · rw [show PEnd.sgn (.inr (.inr z)) = 1 from if_pos h, stdVal_pos, frStd, frPer, frCov, if_pos h, if_pos h]
  · rw [show PEnd.sgn (.inr (.inr z)) = -1 from if_neg h, stdVal_neg, frStd, frPer, frCov, if_neg h, if_neg h]

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The remainder at a free puncture is an sc-smooth function of the map. -/
theorem exists_freeH (z : FreePunct B) : ∃ h : (ZSp δ hB N) 0 → (frSc N δ B z.1) 0, IsScSmooth (E := ZSp δ hB N) (F := frSc N δ B z.1) univ h ∧ ∀ v, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) = frStd L z.1 ((ZSp.par v).2 z) p + halfP (h v) (upP p) := by
  let _ := hB.fintypeFree
  have p1 : z.1 ∈ B.punct := PEnd.pt_mem (.inr (.inr z))
  have m1 := (mem_pts_iff hB).2 (Or.inl p1)
  obtain ⟨T, hT⟩ := exists_freeRead (N := N) (𝔅.isDisk hB m1) m1 (w := δ.wt (B.orbit z.1)) (δ.wt_pos _).le (δ.wt_mono _) (fun m => rfl) (by norm_num)
  have hg : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ z.1)) := L.contDiff hB p1
  have hβ : ContDiff ℝ ∞ β₀ := Real.smoothTransition.contDiff
  have hn : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℝ => q.1.2 z := (contDiff_apply _ _ z).comp (contDiff_snd.comp contDiff_fst)
  have std : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℝ => frStd L z.1 (q.1.2 z) q.2 :=
    ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.comp hn)).prodMk
      (hg.comp ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add (contDiff_snd.comp hn)))
  have per : ∀ (n : ℝ × ℝ) (s t : ℝ), frStd L z.1 n (s, t + 1) = frStd L z.1 n (s, t) := fun n s t => by
    rw [← frStd_eq, ← frStd_eq, stdVal_add_one (PEnd.isEndSign (.inr (.inr z)))]
  obtain ⟨G, hG, hGv⟩ := exists_orbitFamily (N := N) (δ := δ.wt (B.orbit z.1)) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _) (P := NPar B) (O := univ) isOpen_univ
    (f := fun q => (β₀ q.2.1 - 1) • frStd L z.1 (q.1.2 z) q.2) (g := fun _ => 0)
    (((hβ.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const).smul std).contDiffOn contDiff_const.contDiffOn
    (fun p _ s t => by simp only [per]) (fun _ _ _ _ => rfl) (S := 1)
    (fun p _ s hs t => by simp only [Real.smoothTransition.one_of_one_le hs, sub_self, zero_smul]) fun _ _ _ _ _ => rfl
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  have hres : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) univ fun v => ZSp.rest v := (sndSc _ _).isScSmooth hu
  have hG' := IsScSmooth.comp hu (isScDomain_univ _) ((resP N _ _ _).isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hu (isScDomain_univ _) hG hpar (mapsTo_univ _ _)) (mapsTo_univ _ _)
  refine ⟨fun v => T 0 (ZSp.rest v) + resP N _ _ _ 0 (G (ZSp.par v)), (IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hres (mapsTo_univ _ _)).add hu hG',
    fun v p hp => ?_⟩
  have s1 : stdMap 𝔅 L (ZSp.par v) ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) = β₀ p.1 • frStd L z.1 ((ZSp.par v).2 z) p := by
    rw [← frStd_eq]; exact stdMap_polar hB (ZSp.par v) (.inr (.inr z)) hp
  have s2 : (endSystem δ hB).ev (Tgt N) (by norm_num) 0 z.1 (ZSp.rest v) = 0 := (EndSystem.ev_mem (ZSp.rest v)).2.1 _ p1
  rw [halfP_add, halfP_resP, hT _ p hp, s2, sub_zero, mapOf_eq, s1]
  have h2 := (hGv (ZSp.par v) (mem_univ _)).1 ⟨p.1, hp⟩ p.2
  rw [show upP p = (⟨p.1, hp⟩, (p.2 : S¹)) from Prod.ext (clampP_of_nonneg hp) rfl, h2]
  simp only [sub_smul, one_smul]
  abel

/-- **The remainder `h` at a free puncture.** -/
def freeH (z : FreePunct B) (v : (ZSp δ hB N) 0) : (frSc N δ B z.1) 0 := (exists_freeH 𝔅 L hB z).choose v

theorem isScSmooth_freeH (z : FreePunct B) : IsScSmooth (E := ZSp δ hB N) (F := frSc N δ B z.1) univ (freeH 𝔅 L hB z) := (exists_freeH 𝔅 L hB z).choose_spec.1

/-- **The map at a free puncture**: `(±T s + c, γ(±k t + m)) + h(s, t)`. -/
theorem mapOf_free (z : FreePunct B) (v : (ZSp δ hB N) 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) = frStd L z.1 ((ZSp.par v).2 z) p + halfP (freeH 𝔅 L hB z v) (upP p) := (exists_freeH 𝔅 L hB z).choose_spec.2 v p hp

theorem exists_extFr (z : FreePunct B) : ∃ T : ScOperator (frSc N δ B z.1) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)), ∀ h,
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) (T 0 h) = β₀ p.1 • halfP h (upP p)) ∧
      ∀ q, q ∉ 𝔅.disc z.1 → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (T 0 h) = 0 := by
  have m1 := (mem_pts_iff hB).2 (Or.inl (PEnd.pt_mem (.inr (.inr z))))
  obtain ⟨T, hT⟩ := exists_freeExt (N := N) (𝔅.isDisk hB m1) m1 (w := δ.wt (B.orbit z.1)) (δ.wt_pos _).le (δ.wt_mono _) (fun m => rfl) (by norm_num)
  exact ⟨T, fun h => ⟨(hT h).1, fun q hq => (hT h).2 q (Or.inl hq)⟩⟩

/-- **Extension by zero from the disc of a free puncture**, with the cut-off `β(s)`. -/
def extFr (z : FreePunct B) : ScOperator (frSc N δ B z.1) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) := (exists_extFr 𝔅 hB z).choose

variable {𝔅 hB} in
theorem extFr_spec {z : FreePunct B} (h : (frSc N δ B z.1) 0) :
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) (extFr 𝔅 hB z 0 h) = β₀ p.1 • halfP h (upP p)) ∧
      ∀ q, q ∉ 𝔅.disc z.1 → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (extFr 𝔅 hB z 0 h) = 0 := (exists_extFr 𝔅 hB z).choose_spec h

theorem frPer_congr {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {z : (NodedSurface.sigma Y).S} {z' : (NodedSurface.sigma Y').S}
    (h : B'.orbit z' = B.orbit z) (hp : z ∈ B.pos ↔ z' ∈ B'.pos) : frPer B' z' = frPer B z ∧ frCov B' z' = frCov B z := by
  constructor
  · simp only [frPer, perOf, h]
    by_cases h1 : z ∈ B.pos
    · rw [if_pos h1, if_pos (hp.1 h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 (hp.2 h2)]
  · simp only [frCov, covOf, h]
    by_cases h1 : z ∈ B.pos
    · rw [if_pos h1, if_pos (hp.1 h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 (hp.2 h2)]

/-- Functions with values in the spaces with the weights of equal orbits. -/
theorem exists_wt_congr {X : ScBanach} {O : Set (X 0)} {o o' : OrbitsStar H} (h : o' = o) {f : X 0 → (posSc N (δ.wt o) (δ.wt_pos _).le (δ.wt_mono _)) 0} (hf : IsScSmooth O f) :
    ∃ f' : X 0 → (posSc N (δ.wt o') (δ.wt_pos _).le (δ.wt_mono _)) 0, IsScSmooth O f' ∧ ∀ x q, halfP (f' x) q = halfP (f x) q := by
  subst h
  exact ⟨f, hf, fun _ _ => rfl⟩

/-- Parametrizations of the same orbit differ by a rotation. -/
theorem exists_loopR_rot {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} (L : BaseLoops B N) (L₁ : BaseLoops B' N) (hL : L₁.emb = L.emb)
    {z : (NodedSurface.sigma Y).S} {z' : (NodedSurface.sigma Y').S} (hz : B.orbit z ≠ none) (h : B'.orbit z' = B.orbit z) :
    ∃ m : ℝ, ∀ t : ℝ, loopR (L.emb ∘ L.γ z) t = loopR (L₁.emb ∘ L₁.γ z') (t + m) := by
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 hz
  obtain ⟨γ, h1, h2⟩ := L.mem _ _ hP
  obtain ⟨γ', h1', h2'⟩ := L₁.mem _ _ (h.trans hP)
  obtain ⟨c, hc⟩ := (P.1.mem_reps_iff h1').1 h1
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine ⟨m, fun t => ?_⟩
  rw [loopR, loopR, comp_apply, comp_apply, h2, h2', hL, hc, AddCircle.coe_add]

end Free

/-! ## 2. Lifts of holomorphic isomorphisms -/

section Lift

variable {m : ℕ} {X Y : NodalSurface m}

/-- **A lift of an isomorphism of glued surfaces is holomorphic** for the structures `k'`, `k` on `S'`, `S`. -/
theorem lift_holo {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {c : PlumbingPar X} {c' : PlumbingPar Y} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S}
    (hk : 𝒟.AgreesOn k) (hk' : 𝒟'.AgreesOn k') (χ : (𝒟'.glueC c' k' hk').Iso (𝒟.glueC c k hk)) {p : Y.S} (hp : p ∈ 𝒟'.dom c') {σ : Y.S → X.S}
    (hσ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p) (hd : σ p ∈ 𝒟.dom c) (he : ∀ᶠ y in 𝓝 p, 𝒟.proj c (σ y) = χ.φ (𝒟'.proj c' y)) (v : E2) :
    (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p (k'.J p v)) = k.J (σ p) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p v) := by
  have hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.φ (𝒟'.proj c' p) := χ.φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have a1 := mfderiv_comp p (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hd) hσ
  have a2 := mfderiv_comp p hg (GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb c') hp)
  have a3 : (𝒟.proj c ∘ σ) =ᶠ[𝓝 p] (χ.φ ∘ 𝒟'.proj c') := he
  rw [a3.mfderiv_eq] at a1
  have a4 := a2.symm.trans a1
  have key : ∀ w : E2, (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.φ (𝒟'.proj c' p) ((𝒟'.plumb c').dproj p w)) = (𝒟.plumb c).dproj (σ p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p w) := fun w =>
    congrArg (fun L : E2 →L[ℝ] E2 => L w) a4
  have a5 := he.self_of_nhds
  have a6 := congrArg (fun L : E2 →L[ℝ] E2 => L ((𝒟'.plumb c').dproj p v)) (χ.holo (𝒟'.proj c' p))
  refine (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hd).1 ?_
  refine (key _).symm.trans ?_
  refine Eq.trans ?_ (proj_holo hk hd _).symm
  refine (congrArg (fun w : E2 => (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ.φ (𝒟'.proj c' p) w)) (proj_holo hk' hp v)).trans ?_
  refine a6.trans ?_
  refine (congrArg (fun w : E2 => (gluedJ hk).J (χ.φ (𝒟'.proj c' p)) w) (key v)).trans ?_
  rw [a5]

/-- **A map which commutes with the complex structures at a point, in holomorphic charts.** -/
theorem read_holo {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Y.S ℂ} (hφ : P1soHolChart X φ) (hψ : P1soHolChart Y ψ) {σ : Y.S → X.S} {z : ℂ} (hz : z ∈ ψ.target)
    (hσ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ (ψ.symm z)) (hs : σ (ψ.symm z) ∈ φ.source)
    (hh : ∀ v : E2, (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ (ψ.symm z) (Y.j.J (ψ.symm z) v)) = X.j.J (σ (ψ.symm z)) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ (ψ.symm z) v)) :
    DifferentiableAt ℂ (fun z => φ (σ (ψ.symm z))) z ∧ (Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ (ψ.symm z)) → deriv (fun z => φ (σ (ψ.symm z))) z ≠ 0) := by
  have h1 := hψ.mdiff_symm hz
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => σ (ψ.symm z)) z := MDifferentiableAt.comp z hσ h1
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => φ (σ (ψ.symm z))) z := MDifferentiableAt.comp z (hφ.mdiff hs) h2
  have h4 : DifferentiableAt ℝ (fun z => φ (σ (ψ.symm z))) z := mdifferentiableAt_iff_differentiableAt.1 h3
  have e2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => σ (ψ.symm z)) z = _ := mfderiv_comp (g := σ) (f := ψ.symm) z hσ h1
  have e3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => φ (σ (ψ.symm z))) z = _ := mfderiv_comp (g := φ) (f := fun z => σ (ψ.symm z)) z (hφ.mdiff hs) h2
  have h5 : ∀ v : ℂ, fderiv ℝ (fun z => φ (σ (ψ.symm z))) z v = X.areaMD φ (σ (ψ.symm z)) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ (ψ.symm z) (P1soHolChart.Dsymm ψ z v)) := fun v => by
    rw [← mfderiv_eq_fderiv, e3, e2]; rfl
  have h6 : DifferentiableAt ℂ (fun z => φ (σ (ψ.symm z))) z := by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4, ?_⟩
    have h7 := hψ.Dsymm_I hz 1
    rw [mul_one] at h7
    rw [h5, h5, smul_eq_mul, h7]
    exact (congrArg (X.areaMD φ (σ (ψ.symm z))) (hh _)).trans (hφ.holo _ hs _)
  refine ⟨h6, fun hi h0 => ?_⟩
  have h7 : fderiv ℝ (fun z => φ (σ (ψ.symm z))) z 1 = 0 := by
    rw [h6.fderiv_restrictScalars ℝ]
    simpa using h0
  rw [h5] at h7
  have h8 := areaMD_injective hφ hs (h7.trans (map_zero _).symm)
  have h9 : P1soHolChart.Dsymm ψ z 1 = 0 := hi (h8.trans (map_zero _).symm)
  have h10 := hψ.D_Dsymm hz 1
  rw [h9, map_zero] at h10
  exact zero_ne_one h10

end Lift

section Germ

variable {L : Type} {α α' : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O}
  {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}

/-- **The inverse isomorphisms near a fixed marked point.** Let `y_i` be a marked point off the discs, `φ`, `ψ` holomorphic charts at `y_i` and at `i`, in which `j(v)` and `j'(v')` are the given
structures near the points. For the parameters `(o, x)` with `x_i = y_i` the inverse of `φ_{o,x}` is in these charts `z ↦ f((o, x), z)`, with a smooth `f`, defined for all parameters, which is
holomorphic in `z`, with `f(·, 0) = 0` and `∂_z f ≠ 0`. -/
theorem PtGerm.exists_fixedRead [Fintype α'.marks] (g : PtGerm χ y) (hy : IsStartPt χ y) (i : α'.marks) (hi : y i ∉ F.𝒟.union) {φ : OpenPartialHomeomorph α.X.S ℂ} {ψ : OpenPartialHomeomorph α'.X.S ℂ}
    (hφ : P1soHolChart α.X φ) (hφ1 : y i ∈ φ.source) (hφ0 : φ (y i) = 0) (hψ : P1soHolChart α'.X ψ) (hψ1 : i.1 ∈ ψ.source) (hψ0 : ψ i.1 = 0)
    (hj : ∀ᶠ p in 𝓝 (y i), ∀ v ∈ F.𝔡.V, (F.𝔡.j v).J p = α.X.j.J p) (hj' : ∀ᶠ p in 𝓝 i.1, ∀ v ∈ F'.𝔡.V, (F'.𝔡.j v).J p = α'.X.j.J p) :
    ∃ f : (F.Param × (α'.marks → E2)) × ℂ → ℂ, (∀ᶠ q in 𝓝 ((o₀.1, ptZero y), (0 : ℂ)), ContDiffAt ℝ ∞ f q) ∧
      (∀ᶠ q : (F.Param × (α'.marks → E2)) × ℂ in 𝓝 ((o₀.1, ptZero y), (0 : ℂ)), DifferentiableAt ℂ (fun z => f (q.1, z)) q.2) ∧ (∀ᶠ w in 𝓝 (o₀.1, ptZero y), f (w, 0) = 0) ∧
      deriv (fun z => f ((o₀.1, ptZero y), z)) 0 ≠ 0 ∧ ∀ᶠ q : (F.Param × (α'.marks → E2)) × ℂ in 𝓝 ((o₀.1, ptZero y), (0 : ℂ)), q.1.2 i = ptZero y i →
        φ.symm (f q) ∈ F.𝒟.dom (GluingProfile.exponential.par (ptTau F y q.1).1) ∧ F.𝒟.proj (GluingProfile.exponential.par (ptTau F y q.1).1) (φ.symm (f q)) =
          g.inv (ptTau F y q.1) (F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y q.1))) (ψ.symm q.2)) := by
  classical
  set w₀ : F.Param × (α'.marks → E2) := (o₀.1, ptZero y) with hw₀
  have hiu : i.1 ∉ F'.𝒟.union := fun h => disjoint_left.1 F'.off_marks h i.2
  have hd : ∀ c : PlumbingPar α.X, y i ∈ F.𝒟.dom c := fun c => mem_dom_of_not_mem fun x hx => hi (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have hd' : ∀ c : PlumbingPar α'.X, i.1 ∈ F'.𝒟.dom c := fun c => mem_dom_of_not_mem fun x hx => hiu (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have uniq : ∀ {c : PlumbingPar α.X} {q : α.X.S}, q ∈ F.𝒟.dom c → F.𝒟.proj c (y i) = F.𝒟.proj c q → y i = q := fun {c q} hqd h => by
    rcases (proj_eq_iff (hd c) hqd).1 h with h | ⟨x, h⟩
    · exact h
    · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hi
  -- the parameters with `x_i = y_i`
  let r : F.Param × (α'.marks → E2) → F.Param × (α'.marks → E2) := fun w => (w.1, Function.update w.2 i (ptZero y i))
  have hr : ContDiff ℝ ∞ r := contDiff_fst.prodMk (contDiff_pi.2 fun j => by
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; exact contDiff_const
    · simp only [Function.update_of_ne h]; exact (contDiff_apply ℝ E2 j).comp contDiff_snd)
  have hr1 : ∀ w, w.2 i = ptZero y i → r w = w := fun w h => Prod.ext rfl (by simp only [r]; rw [← h, Function.update_eq_self])
  have hr0 : r w₀ = w₀ := hr1 _ rfl
  have hri : ∀ w, (r w).2 i = ptZero y i := fun w => Function.update_self _ _ _
  have cr : Tendsto r (𝓝 w₀) (𝓝 w₀) := by have := hr.continuous.tendsto w₀; rwa [hr0] at this
  have hpt : ∀ w : F.Param × (α'.marks → E2), w.2 i = ptZero y i → (ptTau F y w).2.2 i = y i := fun w h => by
    change (chartAt E2 (y i)).symm (w.2 i) = y i
    rw [h]; exact (chartAt E2 (y i)).left_inv (mem_chart_source E2 _)
  -- the lifts
  obtain ⟨Φ, a1, -, a3⟩ := g.smoothIsoAt.self_of_nhds.lifts' i.1 (hd' _) fun hn => hiu (mem_union.2 ⟨⟨i.1, hn⟩, self_mem_cdisk ⟨i.1, hn⟩ zero_le_one⟩)
  have a4 := g.eventually_smooth
  have a5 := (PtGerm.tendsto_ptTau y o₀).eventually (g.apply_point hy)
  -- the point `y_i`
  have b1 : ∀ᶠ w in 𝓝 w₀, w.2 i = ptZero y i → Φ (w, i.1) = y i := by
    have ht : Tendsto (fun w : F.Param × (α'.marks → E2) => (w, i.1)) (𝓝 w₀) (𝓝 (w₀, i.1)) := (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [ht.eventually a3, a4, a5] with w c1 c2 c3 hw
    refine (uniq c1.1 ?_).symm
    refine Eq.trans ?_ c1.2.symm
    have c4 := c3 i
    rw [hpt w hw] at c4
    exact ((PtGerm.inv_apply g c2).1 _).symm.trans (congrArg (g.inv (ptTau F y w)) c4)
  have b2 : Φ (w₀, i.1) = y i := b1.self_of_nhds rfl
  have hψs : ψ.symm 0 = i.1 := by rw [← hψ0]; exact ψ.left_inv hψ1
  have h0t : (0 : ℂ) ∈ ψ.target := hψ0 ▸ ψ.map_source hψ1
  -- convergence
  have t1 : Tendsto (fun q : (F.Param × (α'.marks → E2)) × ℂ => (r q.1, ψ.symm q.2)) (𝓝 (w₀, 0)) (𝓝 (w₀, i.1)) := by
    refine (cr.comp (continuous_fst.tendsto _)).prodMk_nhds ?_
    have h1 : Tendsto ψ.symm (𝓝 0) (𝓝 i.1) := by have := ψ.continuousAt_symm h0t; rwa [ContinuousAt, hψs] at this
    exact h1.comp (continuous_snd.tendsto (w₀, (0 : ℂ)))
  have cΦ : Tendsto Φ (𝓝 (w₀, i.1)) (𝓝 (y i)) := by
    have h1 : Tendsto Φ (𝓝 (w₀, i.1)) (𝓝 (Φ (w₀, i.1))) := a1.self_of_nhds.continuousAt
    rwa [b2] at h1
  have e1 : ∀ᶠ q : (F.Param × (α'.marks → E2)) × ℂ in 𝓝 (w₀, (0 : ℂ)), q.2 ∈ ψ.target := (continuous_snd.tendsto (w₀, (0 : ℂ))).eventually (ψ.open_target.mem_nhds h0t)
  have e2 := t1.eventually a1
  have e3 := t1.eventually (cΦ.eventually (φ.open_source.mem_nhds hφ1))
  -- holomorphic
  have key : ∀ᶠ q : (F.Param × (α'.marks → E2)) × ℂ in 𝓝 (w₀, (0 : ℂ)), DifferentiableAt ℂ (fun z => φ (Φ (r q.1, ψ.symm z))) q.2 ∧ deriv (fun z => φ (Φ (r q.1, ψ.symm z))) q.2 ≠ 0 := by
    have t2 : Tendsto (fun q : (F.Param × (α'.marks → E2)) × α'.X.S => q.2) (𝓝 (w₀, i.1)) (𝓝 i.1) := continuous_snd.tendsto (w₀, i.1)
    have t3 : Tendsto (fun q : (F.Param × (α'.marks → E2)) × ℂ => r q.1) (𝓝 (w₀, 0)) (𝓝 w₀) := cr.comp (continuous_fst.tendsto _)
    filter_upwards [e1, e2, e3, t1.eventually a3.eventually_nhds, t3.eventually a4, t1.eventually (cΦ.eventually hj), t1.eventually (t2.eventually hj'),
      t1.eventually (t2.eventually ((F'.𝒟.isClosed_union).isOpen_compl.mem_nhds hiu))] with q c1 c2 c3 c4 c5 c6 c7 c8
    obtain ⟨χ', hχ'⟩ := c5.iso
    have c9 : ∀ ζ, g.inv (ptTau F y (r q.1)) ζ = χ'.symm.φ ζ := fun ζ => χ'.φ.injective ((hχ' _).trans (((PtGerm.inv_apply g c5).2 ζ).trans (χ'.φ.apply_symm_apply ζ).symm))
    have hι : ContMDiffAt 𝓘(ℝ, E2) (𝓘(ℝ, F.Param × (α'.marks → E2)).prod 𝓘(ℝ, E2)) ∞ (fun p : α'.X.S => (r q.1, p)) (ψ.symm q.2) := contMDiffAt_const.prodMk contMDiffAt_id
    have hσ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => Φ (r q.1, p)) (ψ.symm q.2) := (ContMDiffAt.comp _ c2 hι).mdifferentiableAt (by simp)
    have c10 : ∀ᶠ p in 𝓝 (ψ.symm q.2), F.𝒟.proj (GluingProfile.exponential.par (ptTau F y (r q.1)).1) (Φ (r q.1, p)) =
        χ'.symm.φ (F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y (r q.1)))) p) := (hι.continuousAt.eventually c4).mono fun p hp => hp.2.trans (c9 _)
    have hpd : ψ.symm q.2 ∈ F'.𝒟.dom (F'.c .exponential (g.μ (ptTau F y (r q.1)))) := mem_dom_of_not_mem fun x hx => c8 (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
    have h1 := lift_holo (ptTau F y (r q.1)).2.1.2 (F'.agreesOn (g.μ (ptTau F y (r q.1)))) χ'.symm.1 hpd hσ c4.self_of_nhds.1 c10
    have h2 := injective_mfderiv_lift (𝒟 := F.𝒟) (𝒟' := F'.𝒟) (g := χ'.symm.φ) hpd (χ'.symm.φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (χ'.symm.φ.mfderivToContinuousLinearEquiv (by simp) _).injective hσ c4.self_of_nhds.1 c10
    have h3 := read_holo (σ := fun p => Φ (r q.1, p)) hφ hψ c1 hσ c3 fun v => by
      have h4 := h1 v
      rw [c7 _ (F'.v_mem _)] at h4
      refine h4.trans ?_
      exact congrArg (fun T : E2 →L[ℝ] E2 => T _) (c6 _ (F.v_mem (optO F (r q.1).1)))
    exact ⟨h3.1, h3.2 h2⟩
  have hf0 : ∀ᶠ w in 𝓝 w₀, φ (Φ (r w, ψ.symm 0)) = 0 := by
    filter_upwards [cr.eventually b1] with w c1
    rw [hψs, c1 (hri w), hφ0]
  refine ⟨fun q => φ (Φ (r q.1, ψ.symm q.2)), ?_, key.mono fun q hq => hq.1, hf0, ?_, ?_⟩
  · filter_upwards [e1, e2, e3] with q c1 c2 c3
    have h1 : ContMDiffAt 𝓘(ℝ, (F.Param × (α'.marks → E2)) × ℂ) (𝓘(ℝ, F.Param × (α'.marks → E2)).prod 𝓘(ℝ, E2)) ∞ (fun q : (F.Param × (α'.marks → E2)) × ℂ => (r q.1, ψ.symm q.2)) q :=
      ((hr.comp contDiff_fst).contMDiff.contMDiffAt).prodMk (ContMDiffAt.comp q (hψ.smooth_symm _ c1) contDiff_snd.contMDiff.contMDiffAt)
    exact (ContMDiffAt.comp (g := φ) q (hφ.smooth _ c3) (ContMDiffAt.comp (g := Φ) q c2 h1)).contDiffAt
  · have := key.self_of_nhds.2
    exact this
  · filter_upwards [e3, t1.eventually a3] with q c1 c2 hq
    have h1 : ∀ w, w = q.1 → Φ (w, ψ.symm q.2) ∈ F.𝒟.dom (GluingProfile.exponential.par (ptTau F y w).1) ∧ F.𝒟.proj (GluingProfile.exponential.par (ptTau F y w).1) (Φ (w, ψ.symm q.2)) =
          g.inv (ptTau F y w) (F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y w))) (ψ.symm q.2)) →
        Φ (w, ψ.symm q.2) ∈ F.𝒟.dom (GluingProfile.exponential.par (ptTau F y q.1).1) ∧ F.𝒟.proj (GluingProfile.exponential.par (ptTau F y q.1).1) (Φ (w, ψ.symm q.2)) =
          g.inv (ptTau F y q.1) (F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y q.1))) (ψ.symm q.2)) := by rintro _ rfl h; exact h
    have h2 := h1 _ (hr1 _ hq) c2
    rw [← φ.left_inv c1] at h2
    exact h2

end Germ

/-! ## 3. The new map near a free puncture -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- The coordinate at a free puncture on its piece, on the closed unit disc. -/
theorem pieceChart_free_symm (𝔅 : BuildingDisks B) {c : I} {p : (Y c).S} (hz : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    w ∈ (pieceChart c (𝔅.free _ hz)).target ∧ (⟨c, (pieceChart c (𝔅.free _ hz)).symm w⟩ : (NodedSurface.sigma Y).S) = (𝔅.free _ hz).symm w := by
  set ψ := 𝔅.free _ hz
  have hh := 𝔅.free_hol _ hz
  have ht : closedBall (0 : ℂ) 1 ⊆ ψ.target := 𝔅.free_target _ hz
  have h0 : ψ.symm 0 = ⟨c, p⟩ := by rw [← hh.2.1]; exact ψ.left_inv hh.1
  obtain ⟨q, hq⟩ : ∃ q : (Y c).S, ψ.symm w = ⟨c, q⟩ := by
    let _ : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    have h2 : IsLocallyConstant fun x : (NodedSurface.sigma Y).S => x.1 := (IsLocallyConstant.iff_continuous _).2 (continuous_sigma fun _ => continuous_const)
    have h3 : (ψ.symm w).1 = c := (h2.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (ψ.continuousOn_symm.mono ht))
      ⟨w, hw, rfl⟩ ⟨0, mem_closedBall_self zero_le_one, h0⟩)
    generalize ψ.symm w = z at h3 ⊢
    obtain ⟨c', q⟩ := z
    obtain rfl : c' = c := h3
    exact ⟨q, rfl⟩
  have h2 : pieceChart c ψ q = w := by rw [pieceChart_apply, ← hq]; exact ψ.right_inv (ht hw)
  have h3 : q ∈ (pieceChart c ψ).source := (pieceChart_source c ψ q).2 (hq ▸ ψ.map_target (ht hw))
  refine ⟨h2 ▸ (pieceChart c ψ).map_source h3, ?_⟩
  rw [← h2, (pieceChart c ψ).left_inv h3, h2, hq]

end Disc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

/-- The closed disc of a free puncture does not meet the discs of the nodal points. -/
theorem free_notMem_union (𝓕 : BuildingFamily B P F₀) {c : I} {x q : (Y c).S} (hz : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos)
    (hq : (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ (𝓕.𝔅.free _ hz).symm '' closedBall 0 1) : q ∉ (𝓕.S.G c).𝒟.union := fun h => by
  obtain ⟨y, hy⟩ := mem_union.1 h
  rw [← 𝓕.discs c] at hy
  exact Set.disjoint_left.1 (𝓕.𝔅.free_nodal _ hz c y) hq (mem_image_of_mem _ hy)

/-- `j(v) = j` near a free puncture, for all `v`, on the piece. -/
theorem free_agrees_near (𝓕 : BuildingFamily B P F₀) {c : I} {x : (Y c).S} (hz : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos) :
    ∀ᶠ p in 𝓝 x, ∀ v ∈ (𝓕.S.G c).𝔡.V, ((𝓕.S.G c).𝔡.j v).J p = (Y c).j.J p := by
  obtain ⟨h1, h2, -⟩ := 𝓕.𝔅.free_hol _ hz
  have h3 : Tendsto (𝓕.𝔅.free _ hz) (𝓝 ⟨c, x⟩) (𝓝 (𝓕.𝔅.free _ hz ⟨c, x⟩)) := (𝓕.𝔅.free _ hz).continuousAt h1
  rw [h2] at h3
  have h4 : ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 ⟨c, x⟩, y ∈ (𝓕.𝔅.free _ hz).symm '' closedBall 0 1 := by
    filter_upwards [(𝓕.𝔅.free _ hz).open_source.mem_nhds h1, h3 (closedBall_mem_nhds 0 one_pos)] with y h4 h5
    exact ⟨_, h5, (𝓕.𝔅.free _ hz).left_inv h4⟩
  have h5 : Continuous fun p : (Y c).S => (⟨c, p⟩ : (NodedSurface.sigma Y).S) := (isOpenEmbedding_pieceMk (Y := Y) c).continuous
  filter_upwards [(h5.tendsto x).eventually h4] with p hp
  exact 𝓕.free_agrees _ hz c p hp

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] {M : MovedPoints D K' hP} {lam' : Fin (B'.top + 1) → ℝ}

/-- **The free puncture of the first building over a free puncture of the second one**, with the same sign. -/
theorem _root_.SFT.BuildingFamily.MoveData.free_pre (D : MoveData S) {c : I} {y : (Y' (D.e c)).S} (hy : (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∈ B'.neg ∪ B'.pos) :
    ∃ i : (markedPieces B' P' (D.e c)).marks, i.1 = y ∧ markLabel (markedPieces B' P' (D.e c)) i ≠ PointLabel.extra ∧
      (⟨c, D.y c i⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos ∧ ((⟨c, D.y c i⟩ : (NodedSurface.sigma Y).S) ∈ B.pos ↔ (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∈ B'.pos) := by
  have ha' := (𝓕'.T.isUniformizing (D.e c)).adm
  have hi : y ∈ (markedPieces B' P' (D.e c)).marks := mem_marks_markedPieces.2 (hy.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h))
  have hm : ∀ l, l ≠ PointLabel.extra → y ∈ (markedPieces B' P' (D.e c)).P l → markLabel (markedPieces B' P' (D.e c)) ⟨y, hi⟩ ≠ PointLabel.extra := fun l hl h h' =>
    disjoint_left.1 (ha'.disjoint _ _ hl) h (by have := mem_markLabel (markedPieces B' P' (D.e c)) ⟨y, hi⟩; rwa [h'] at this)
  refine ⟨⟨y, hi⟩, rfl, ?_⟩
  rcases hy with h | h
  · have h1 : (⟨c, D.y c ⟨y, hi⟩⟩ : (NodedSurface.sigma Y).S) ∈ B.neg := D.label c ⟨y, hi⟩ .neg (by simp) h
    exact ⟨hm .neg (by simp) h, Or.inl h1, fun h2 => absurd h2 (disjoint_left.1 hB.neg_pos h1), fun h2 => absurd h2 (disjoint_left.1 hB'.neg_pos h)⟩
  · have h1 : (⟨c, D.y c ⟨y, hi⟩⟩ : (NodedSurface.sigma Y).S) ∈ B.pos := D.label c ⟨y, hi⟩ .pos (by simp) h
    exact ⟨hm .pos (by simp) h, Or.inr h1, fun _ => h, fun _ => h1⟩

/-- **The new map near a free puncture** (12.1, Step 3). Let `z' = (e(c), y)` be a free puncture of the second building. There is a free puncture `z = (c, x)` of the first building with the same
sign, `φ₀[z] = [z']`, and near `p₀` there are sc-smooth functions `(c', m')` and `h'`, `h'` with values in `H^{3,δ}(ℝ⁺ × S¹)` with the weights of the orbit at `z`, such that the new map is
`(±T s + c', γ(±k t + m')) + h'(s, t)` on the closed disc of `z'`. -/
theorem Heights.exists_freeCoord (T : M.Heights lam') (hβ : IsCutoff β) {c : I} {y : (Y' (D.e c)).S} (hy : (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∈ B'.neg ∪ B'.pos) :
    ∃ x : (Y c).S, (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos ∧ ((⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.pos ↔ (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∈ B'.pos) ∧
      x ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y ∧
      ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → ℝ × ℝ, IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (ℝ × ℝ)) O v ∧
        ∃ h' : (𝓕.PSp N hB) 0 → (frSc N δ B ⟨c, x⟩) 0, IsScSmooth (E := 𝓕.PSp N hB) (F := frSc N δ B ⟨c, x⟩) O h' ∧ ∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → ∀ y' : (Y' (D.e c)).S,
          (⟨D.e c, y'⟩ : (NodedSurface.sigma Y').S) = (NodedSurface.sigma Y').polar (𝓕'.𝔅.chart ⟨D.e c, y⟩) q →
            M.newVal lam' p c y' = frStd L ⟨c, x⟩ (v p) q + halfP (h' p) (upP q) := by
  have hO := M.param p₀ M.mem_U
  have hdW := isScDomain_open (X := 𝓕.PSp N hB) T.isOpen_W
  obtain ⟨i, rfl, hl, hz, hpos⟩ := D.free_pre hy
  set x := D.y c i with hx
  have dx := (D.start c).mem_dom i
  have k3 : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) i.1 := (D.eq c _).trans (congrArg (Sigma.mk (D.e c)) ((D.start c).apply i))
  have dy : i.1 ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) := (𝓕'.T.F (D.e c)).marks_dom .exponential _ i.2
  have hfl := S.floor c _ dx _ _ dy k3
  refine ⟨x, hz, hpos, dx, k3, ?_⟩
  -- the coordinates
  set z : FreePunct B := ⟨⟨c, x⟩, hz⟩ with hzd
  set z' : FreePunct B' := ⟨⟨D.e c, i.1⟩, hy⟩ with hzd'
  set φ := pieceChart c (𝓕.𝔅.free _ hz) with hφd
  set ψ := pieceChart (D.e c) (𝓕'.𝔅.free _ hy) with hψd
  have hφ : P1soHolChart (Y c) φ := pieceChart_isHolChart (𝓕.𝔅.free_hol _ hz)
  have hψ : P1soHolChart (Y' (D.e c)) ψ := pieceChart_isHolChart (𝓕'.𝔅.free_hol _ hy)
  have hxu : x ∉ (𝓕.S.G c).𝒟.union := 𝓕.free_notMem_union hz ⟨0, mem_closedBall_self zero_le_one, by
    have h := 𝓕.𝔅.free_hol _ hz
    rw [← h.2.1]; exact (𝓕.𝔅.free _ hz).left_inv h.1⟩
  have cφ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨c, φ.symm w⟩ : (NodedSurface.sigma Y).S) = (𝓕.𝔅.free _ hz).symm w := fun hw => (pieceChart_free_symm 𝓕.𝔅 hz hw).2
  have cψ : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (⟨D.e c, ψ.symm w⟩ : (NodedSurface.sigma Y').S) = (𝓕'.𝔅.free _ hy).symm w := fun hw => (pieceChart_free_symm 𝓕'.𝔅 hy hw).2
  -- the isomorphisms
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := (D.g c).exists_fixedRead (D.start c) i hxu hφ ((pieceChart_source c _ _).2 (𝓕.𝔅.free_hol _ hz).1) (𝓕.𝔅.free_hol _ hz).2.1 hψ
    ((pieceChart_source (D.e c) _ _).2 (𝓕'.𝔅.free_hol _ hy).1) (𝓕'.𝔅.free_hol _ hy).2.1 (𝓕.free_agrees_near hz) (𝓕'.free_agrees_near hy)
  have hθ0 : M.theta p₀ c = ((𝓕.parO p₀ c).1, ptZero (D.y c)) := (congrArg (fun ξ => D.w K' (p₀, ξ) c) M.start).trans (D.w_base K' hP hO c)
  have hθi : ∀ p, (M.theta p c).2 i = ptZero (D.y c) i := fun p => dif_neg fun h =>
    disjoint_left.1 ((𝓕'.T.isUniformizing (D.e c)).adm.disjoint _ _ hl) (mem_markLabel _ i) (hP h)
  rw [← hθ0] at f1 f2 f3 f4 f5
  -- the data
  have hp1 : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB N) T.W fun p => p.1 :=
    IsScSmooth.of_subset hdW (subset_univ _) ((ScBanach.fstOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _))
  have hpv := IsScSmooth.comp hdW (isScDomain_univ _) (isScSmooth_gV (δ := δ) (hB := hB) (N := N)) hp1 (mapsTo_univ _ _)
  let _ := hB.fintypeFree
  have hpar : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (NPar B)) T.W fun p => ZSp.par p.1.2.2 :=
    IsScSmooth.comp hdW (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ (ZSp δ hB N))) hpv (mapsTo_univ _ _)
  have hn : ContDiff ℝ ∞ fun q : NPar B => q.2 z := (contDiff_apply _ _ z).comp contDiff_snd
  have hc : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℝ) T.W fun p => ((ZSp.par p.1.2.2).2 z).1 := isScSmooth_contDiff_comp hdW hpar (g := fun q : NPar B => (q.2 z).1) (contDiff_fst.comp hn)
  have hm : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const ℝ) T.W fun p => ((ZSp.par p.1.2.2).2 z).2 := isScSmooth_contDiff_comp hdW hpar (g := fun q : NPar B => (q.2 z).2) (contDiff_snd.comp hn)
  have hhS : IsScSmooth (E := 𝓕.PSp N hB) (F := frSc N δ B ⟨c, x⟩) T.W fun p => freeH 𝓕.𝔅 L hB z p.1.2.2 := IsScSmooth.comp hdW (isScDomain_univ _) (isScSmooth_freeH 𝓕.𝔅 L hB z) hpv (mapsTo_univ _ _)
  have hθ : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (D.WSp c)) T.W fun p => M.theta p c :=
    IsScSmooth.of_subset hdW T.sub (isScSmooth_of_contDiffOn M.isOpen_U fun m => M.contDiffOn_theta m c)
  have hσ := T.isScSmooth_sh (i := flo hB ⟨c, x⟩) (j := flo hB' ⟨D.e c, i.1⟩) hfl.symm
  obtain ⟨d, e1, e2, e3, e4, hds, T₀, O₁, hO₁, hp₁, hs₁, key⟩ := exists_freeData (X := 𝓕.PSp N hB) T.isOpen_W T.mem_W hc hm hσ hθ f1 f2 f3 f4
  -- the new map near the puncture
  let ub : (𝓕.PSp N hB) 0 → ℂ → Tgt N := fun p w => mapOf δ 𝓕.𝔅 L hB p.1.2.2 ((𝓕.𝔅.free _ hz).symm w)
  have cθ : Tendsto (fun q : (𝓕.PSp N hB) 0 × ℂ => (M.theta q.1 c, q.2)) (𝓝 (p₀, 0)) (𝓝 (M.theta p₀ c, 0)) :=
    ((M.continuousAt_theta M.mem_U c).tendsto.comp (continuous_fst.tendsto (p₀, (0 : ℂ)))).prodMk_nhds (continuous_snd.tendsto (p₀, (0 : ℂ)))
  have f0 : ∀ᶠ q in 𝓝 (M.theta p₀ c, (0 : ℂ)), f q ∈ closedBall (0 : ℂ) 1 := by
    have h1 := f1.self_of_nhds.continuousAt
    rw [ContinuousAt, f3.self_of_nhds] at h1
    exact h1 (closedBall_mem_nhds 0 one_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (cθ.eventually (f0.and f5))
  obtain ⟨T₁, hT₁, hT₁'⟩ : ∃ T₁, max T₀ 0 ≤ T₁ ∧ Real.exp (-2 * Real.pi * T₁) < ε := by
    have lim : Tendsto (fun S : ℝ => Real.exp (-2 * Real.pi * S)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
    exact ((eventually_ge_atTop (max T₀ 0)).and (lim.eventually (gt_mem_nhds hε))).exists
  set O₂ : Set ((𝓕.PSp N hB) 0) := O₁ ∩ ball p₀ ε
  have hO₂ : IsOpen O₂ := hO₁.inter isOpen_ball
  have hp₂ : p₀ ∈ O₂ := ⟨hp₁, mem_ball_self hε⟩
  have hs₂ : O₂ ⊆ T.W := inter_subset_left.trans hs₁
  have hd₂ := isScDomain_open (X := 𝓕.PSp N hB) hO₂
  have hnew : ∀ p ∈ O₂, d.IsNewMap T₁ p (fun q => ub p (expPolar q)) fun w => M.newVal lam' p c (ψ.symm w) := fun p hp => by
    obtain ⟨g1, g2⟩ := key p hp.1
    refine g2 (ub p) _ T₁ ((le_max_left _ _).trans hT₁) fun q hq => ?_
    have hq0 : 0 ≤ q.1 := ((le_max_right _ _).trans hT₁).trans hq
    have hw : expPolar q ∈ closedBall (0 : ℂ) 1 := expPolar_mem_ball hq0
    obtain ⟨g3, g4⟩ := hball (p, expPolar q) (by
      rw [← ball_prod_same]
      refine ⟨hp.2, mem_ball_zero_iff.2 ?_⟩
      rw [General.norm_expPolar']
      exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans_lt hT₁')
    obtain ⟨g5, g6⟩ := g4 (hθi p)
    have g7 := g1 q (((le_max_left _ _).trans hT₁).trans hq)
    set q' := freeMap d.A d.U (d.θ p) q
    have hq' : 0 ≤ q'.1 := by
      have h1 := mem_closedBall_zero_iff.1 (g7 ▸ g3)
      rw [General.norm_expPolar', Real.exp_le_one_iff] at h1
      nlinarith [Real.pi_pos]
    have hpU := T.sub (hs₂ hp)
    have g8 := M.oldVal_eq (L := L) hβ hpU g5 g6.symm
    have g9 : (⟨c, φ.symm (f (M.theta p c, expPolar q))⟩ : (NodedSurface.sigma Y).S) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) q' := by
      rw [cφ g3, g7, chart_free hz]; rfl
    have g10 : φ.symm (f (M.theta p c, expPolar q)) ∉ (𝓕.S.G c).𝒟.union := 𝓕.free_notMem_union hz ⟨_, g3, (cφ g3).symm⟩
    have g11 := polar_notMem_punct 𝓕.𝔅 (.inr (.inr z)) hq'
    have g12 := floor_polar 𝓕.𝔅 hB (.inr (.inr z)) hq'
    have g13 : repVal 𝓕.𝔅 L β p.1 ⟨c, φ.symm (f (M.theta p c, expPolar q))⟩ = tShift (gluedShift p.1.1 (flo hB ⟨c, φ.symm (f (M.theta p c, expPolar q))⟩))
        (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, φ.symm (f (M.theta p c, expPolar q))⟩) := by
      have h1 : ∀ x, φ.symm (f (M.theta p c, expPolar q)) ∉ (𝓕.S.G c).𝒟.disk x 1 := fun x hx => g10 (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
      exact (gval_proj (L := L) hβ (M.glue p hpU) (M.param p hpU) (mem_dom_of_not_mem h1)).symm.trans ((vecGlue_core hβ fun x _ => h1 x).trans
        (shiftedMap_apply 𝓕.𝔅 L p.1 (by rw [g9]; exact g11)))
    have g14 : flo hB ⟨c, φ.symm (f (M.theta p c, expPolar q))⟩ = flo hB ⟨c, x⟩ := Fin.ext (by rw [g9]; exact g12)
    have g15 : flo hB' ⟨D.e c, ψ.symm (expPolar q)⟩ = flo hB' ⟨D.e c, i.1⟩ := Fin.ext (by
      have h1 := floor_polar 𝓕'.𝔅 hB' (.inr (.inr z')) hq0
      rw [cψ hw]
      rwa [show 𝓕'.𝔅.chart (PEnd.pt (.inr (.inr z'))) = 𝓕'.𝔅.free _ hy from chart_free hy] at h1)
    rw [g14] at g13
    have g16 : M.newVal lam' p c (ψ.symm (expPolar q)) = tShift (-M.sh lam' p (flo hB ⟨c, x⟩) (flo hB' ⟨D.e c, ψ.symm (expPolar q)⟩))
        (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, φ.symm (f (M.theta p c, expPolar q))⟩) := M.newVal_eq lam' (g8.trans g13)
    rw [g15, cφ g3] at g16
    exact g16
  -- the new map at the other points of the disc
  have hs : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → ScAt (X := 𝓕.PSp N hB) (δ.wt (B.orbit ⟨c, x⟩)) (δ.wt_pos _).le (δ.wt_mono _) (fun p w => M.newVal lam' p c (ψ.symm w)) p₀ w := fun w hw0 hw => by
    have hw' := mem_closedBall_zero_iff.2 hw
    have h1 : ψ.symm w ∉ (𝓕'.S.G (D.e c)).𝒟.union := 𝓕'.free_notMem_union hy ⟨_, hw', (cψ hw').symm⟩
    refine scAt_symm (X := 𝓕.PSp N hB) hψ (pieceChart_free_symm 𝓕'.𝔅 hy hw').1 (T.surfScAt_newVal hβ (mem_dom_of_not_mem fun x hx => h1 (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)) ?_)
    rintro (h | h)
    · obtain ⟨q, rfl⟩ := General.exists_expPolar hw0
      have hq : 0 ≤ q.1 := by
        rw [General.norm_expPolar', Real.exp_le_one_iff] at hw
        nlinarith [Real.pi_pos]
      have h2 := polar_notMem_punct 𝓕'.𝔅 (.inr (.inr z')) hq
      rw [show 𝓕'.𝔅.chart (PEnd.pt (.inr (.inr z'))) = 𝓕'.𝔅.free _ hy from chart_free hy] at h2
      rw [cψ hw'] at h
      exact h2 h
    · have h2 := mem_nodalPts_sigma.1 h
      exact h1 (mem_union.2 ⟨⟨_, h2⟩, self_mem_cdisk ⟨_, h2⟩ zero_le_one⟩)
  have hds₂ : d.SmoothAt O₂ p₀ := ⟨hO₂, hp₂, IsScSmooth.of_subset hd₂ hs₂ hds.c, IsScSmooth.of_subset hd₂ hs₂ hds.m, IsScSmooth.of_subset hd₂ hs₂ hds.θ, IsScSmooth.of_subset hd₂ hs₂ hds.σ,
    hds.A, hds.U, hds.U_zero⟩
  have hg : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ ⟨c, x⟩)) := L.contDiff hB (PEnd.pt_mem (.inr (.inr z)))
  obtain ⟨O₃, hO₃, hp₃, hs₃, k1, k2, h', hh', hv⟩ := exists_freeLift_pos hg (loopR_per _) (frPer B ⟨c, x⟩) (frCov B ⟨c, x⟩) (δ.wt_lt _) hds₂ (IsScSmooth.of_subset hd₂ hs₂ hhS)
    (u := fun p q => ub p (expPolar q)) (v := fun p w => M.newVal lam' p c (ψ.symm w)) (fun p _ q hq => by
      have h1 := mapOf_free 𝓕.𝔅 L hB z p.1.2.2 hq
      rw [show 𝓕.𝔅.chart z.1 = 𝓕.𝔅.free _ hz from chart_free hz] at h1
      rw [e1, e2]
      exact h1) T₁ hnew hs
  refine ⟨O₃, hO₃, hp₃, hs₃.trans hs₂, fun p => (d.c' (frPer B ⟨c, x⟩) p, d.m' (frCov B ⟨c, x⟩) p), isScSmooth_pairConst (isScDomain_open hO₃) k1 k2, h', hh', fun p hp q hq y' hy' => ?_⟩
  have h1 : y' = ψ.symm (expPolar q) := by
    rw [chart_free hy] at hy'
    exact sigma_mk_injective (β := fun c => (Y' c).S) (hy'.trans (cψ (expPolar_mem_ball hq)).symm)
  rw [h1]
  exact hv p hp q hq

/-- **The same in the coordinates of the second building**, with loops `L₁` for its orbits in the ambient space of the first embedding, if the orbits at `z` and `z'` are equal. -/
theorem Heights.exists_freeCoord' (T : M.Heights lam') (hβ : IsCutoff β) (L₁ : BaseLoops B' N) (hL₁ : L₁.emb = L.emb) (z' : FreePunct B') {c : I} {y : (Y' (D.e c)).S} (hy : z'.1 = ⟨D.e c, y⟩)
    (horb : ∀ x : (Y c).S, x ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) → S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y → B'.orbit ⟨D.e c, y⟩ = B.orbit ⟨c, x⟩) :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → ℝ × ℝ, IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (ℝ × ℝ)) O v ∧
      ∃ h' : (𝓕.PSp N hB) 0 → (frSc N δ B' z'.1) 0, IsScSmooth (E := 𝓕.PSp N hB) (F := frSc N δ B' z'.1) O h' ∧ ∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 → ∀ y' : (Y' (D.e c)).S,
        (⟨D.e c, y'⟩ : (NodedSurface.sigma Y').S) = (NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1) q → M.newVal lam' p c y' = frStd L₁ z'.1 (v p) q + halfP (h' p) (upP q) := by
  obtain ⟨z', hz'⟩ := z'
  obtain rfl : z' = ⟨D.e c, y⟩ := hy
  obtain ⟨x, hz, hpos, dx, hx, O, hO, hp₀, hs, v, hv, h', hh', H⟩ := T.exists_freeCoord hβ hz'
  have ho := horb x dx hx
  obtain ⟨m, hm⟩ := exists_loopR_rot L L₁ hL₁ (z := ⟨c, x⟩) (fun h0 => (hB.orbit_none _).1 h0 (PEnd.pt_mem (.inr (.inr ⟨_, hz⟩)))) ho
  obtain ⟨e1, e2⟩ := frPer_congr ho hpos
  obtain ⟨h'', hh'', H'⟩ := exists_wt_congr (N := N) (δ := δ) (X := 𝓕.PSp N hB) ho hh'
  refine ⟨O, hO, hp₀, hs, fun p => ((v p).1, (v p).2 + m), isScSmooth_contDiff_comp (isScDomain_open hO) hv (g := fun q : ℝ × ℝ => (q.1, q.2 + m)) (by fun_prop), h'', hh'', fun p hp q hq y' hy' => ?_⟩
  rw [H p hp q hq y' hy', H']
  refine congrArg (· + _) (Prod.ext ?_ ?_)
  · simp only [frStd, stdEnd, e1]
  · simp only [frStd, stdEnd, e2, hm, add_assoc]

end MovedPoints

end BuildingFamily

end SFT
