import SFT.Building.BuildingGlue
import SFT.Orbit.CoretractionDescent

/-!
# The coretraction at one pair of punctures or nodal points

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions* (arXiv 1808.04939), Theorem 3.53 for an interface pair, Theorem 2.8 for a nodal pair;
blueprint for the stable buildings, 7.3 and 7.4.

The coretractions of the orbit chapter and of the node are stated here for the readings `ifX`, `ifY`, `ifNeck` and `nodeX`, `nodeY`, `nodeZ` of a map on the two discs of a
pair, as they are used for the maps of a building.

## Main definitions

* `nodeCo hβ a (b, h)`: the coretraction at a nodal pair, for the common value `b` and the two decaying parts `h`; it is the identity for `a = 0`.
* `ifCo hγ₀ hβ hε r P h`: the coretraction at an interface pair, for the parameters `P = (c^x, c^y, m, ϑ)`; it is the identity for `r = 0`.
* `exists_pairExt`, `exists_nodeExt`: the extension by zero of a pair of functions on the two discs, with a cutoff.

## Main results

* **`nodeZ_nodeCo`**, **`ifNeck_ifCo`**: the map on the neck does not change.
* `nodeCo_idem`, `isScSmooth_nodeCo`: idempotence and sc-smoothness at a node.
* **`nodeCo_congr`**, **`ifCo_congr`**: the map on the neck determines the element after the coretraction.
* `nodeZ_low`, `nodeZ_up`, `ifNeck_low`, `ifNeck_up`: for `s ≤ R/2 - 1` the map on the neck is the map on the disc.
* `parGl_ifCo`, `ifCo_diff`, `ifCo_angle`: the gluing parameter, the difference `c^y - c^x` and the angle do not change.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open EndSystem (extFn extFn_mem)

/-! ## 1. Extension by zero from the ends at a pair -/

section PairExt

variable {N : ℕ} {X : NodedSurface} {W : EndSystem X} {φ ψ : OpenPartialHomeomorph X.S ℂ} {x y : X.S}

lemma EndSystem.IsDisk.off (_hφ : W.IsDisk φ x) {q : X.S} (hq : q ∉ φ.symm '' closedBall 0 1) (h : q ∈ φ.source) : 1 ≤ ‖φ q‖ := by
  by_contra hcon
  exact hq ⟨φ q, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, φ.left_inv h⟩

lemma expPolar_mem_ball {p : ℝ × ℝ} (hp : 0 ≤ p.1) : expPolar p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
  rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])

lemma polar_mem_disc (φ : OpenPartialHomeomorph X.S ℂ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : X.polar φ p ∈ φ.symm '' closedBall 0 1 := ⟨_, expPolar_mem_ball hp, rfl⟩

/-- **Extension by zero from the two ends at a pair**, with the cut-off `β(s)`. -/
theorem exists_pairExt (hφ : W.IsDisk φ x) (hψ : W.IsDisk ψ y) (hx : x ∈ W.pts) (hy : y ∈ W.pts)
    (hd : Disjoint (φ.symm '' closedBall 0 1) (ψ.symm '' closedBall 0 1)) {w : ℕ → ℝ} (h0 : 0 ≤ w 0)
    (hw : StrictMono w) (hwx : ∀ m, w m = W.w m x) (hwy : ∀ m, w m = W.w m y) (hℓ : 2 ≤ 3) :
    ∃ T : ScOperator (orbitSc N w h0 hw) (W.sp (Tgt N) 3 hℓ), ∀ h, (∀ p : ℝ × ℝ, 0 ≤ p.1 →
      W.ev (Tgt N) hℓ 0 (X.polar φ p) (T 0 h) = β₀ p.1 • valP h (upP p) ∧
      W.ev (Tgt N) hℓ 0 (X.polar ψ p) (T 0 h) = β₀ p.1 • valN h (dnP p)) ∧
      ∀ q, (q ∉ φ.symm '' closedBall 0 1 ∨ q = x) → (q ∉ ψ.symm '' closedBall 0 1 ∨ q = y) → W.ev (Tgt N) hℓ 0 q (T 0 h) = 0 := by
  obtain ⟨A⟩ := EndSystem.exists_endOps hφ hx (EndSystem.isCut_neckCut hx) isSide_pos (M := modP w h0 hw) two_le_three_add (crdE N) hℓ (fun m => rfl) hwx
  obtain ⟨A'⟩ := EndSystem.exists_endOps hψ hy (EndSystem.isCut_neckCut hy) isSide_neg (M := modN w h0 hw) two_le_three_add (crdE N) hℓ (fun m => rfl) hwy
  have z1 : ∀ v q, (q ∉ φ.symm '' closedBall 0 1 ∨ q = x) → W.ev (Tgt N) hℓ 0 q (A.η 0 v) = 0 := fun v q hq => by
    rcases hq with hq | rfl
    · exact A.η_zero 0 v q fun h => Or.inl (hφ.off hq h)
    · exact A.eta_center hφ 0 v
  have z2 : ∀ v q, (q ∉ ψ.symm '' closedBall 0 1 ∨ q = y) → W.ev (Tgt N) hℓ 0 q (A'.η 0 v) = 0 := fun v q hq => by
    rcases hq with hq | rfl
    · exact A'.η_zero 0 v q fun h => Or.inl (hψ.off hq h)
    · exact A'.eta_center hψ 0 v
  refine ⟨(EndSystem.EndOps.pairEta A A').comp (unswapSc N w h0 hw), fun h => ⟨fun p hp => ?_, fun q h1 h2 => ?_⟩⟩
  · have e : ∀ q, W.ev (Tgt N) hℓ 0 q (((EndSystem.EndOps.pairEta A A').comp (unswapSc N w h0 hw)) 0 h) =
        W.ev (Tgt N) hℓ 0 q (A.η 0 (unswapSc N w h0 hw 0 h).1) + W.ev (Tgt N) hℓ 0 q (A'.η 0 (unswapSc N w h0 hw 0 h).2) := fun q => map_add _ _ _
    constructor
    · rw [e, z2 _ _ (Or.inl (Set.disjoint_left.1 hd (polar_mem_disc φ hp))), add_zero]
      refine crd_ext fun i => (A.η_apply 0 _ p hp i).trans ?_
      rw [crd_smul, valP, crd_ofCrd, neckCut_expPolar, show upP p = (⟨p.1, hp⟩, (p.2 : S¹)) from Prod.ext (clampP_of_nonneg hp) rfl]
      simp only [one_mul]; rfl
    · rw [e, z1 _ _ (Or.inl (Set.disjoint_right.1 hd (polar_mem_disc ψ hp))), zero_add]
      refine crd_ext fun i => (A'.η_apply 0 _ p hp i).trans ?_
      rw [crd_smul, valN, crd_ofCrd, neckCut_expPolar, show dnP p = (⟨-p.1, neg_nonpos.2 hp⟩, ((-p.2 : ℝ) : S¹)) from Prod.ext (clampN_of_nonneg hp) rfl]
      simp only [neg_mul, one_mul]; rfl
  · exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (z1 _ _ h1) (z2 _ _ h2))).trans (add_zero _)

/-- **Extension from the two ends at a nodal pair**, for pairs `(b, h)` with the common value `b`. -/
theorem exists_nodeExt (hφ : W.IsDisk φ x) (hψ : W.IsDisk ψ y) (hD : s(x, y) ∈ W.D)
    (hd : Disjoint (φ.symm '' closedBall 0 1) (ψ.symm '' closedBall 0 1)) {w : ℕ → ℝ} (h0 : 0 ≤ w 0)
    (hw : StrictMono w) (hwx : ∀ m, w m = W.w m x) (hwy : ∀ m, w m = W.w m y) (hℓ : 2 ≤ 3) :
    ∃ T : ScOperator ((ScBanach.const (Tgt N)).prod (orbitSc N w h0 hw)) (W.sp (Tgt N) 3 hℓ), ∀ (b : Tgt N) (h : (orbitSc N w h0 hw) 0), (∀ p : ℝ × ℝ, 0 ≤ p.1 →
      W.ev (Tgt N) hℓ 0 (X.polar φ p) (T 0 (b, h)) = β₀ p.1 • nodeX b h p ∧
      W.ev (Tgt N) hℓ 0 (X.polar ψ p) (T 0 (b, h)) = β₀ p.1 • nodeY b h p) ∧
      W.ev (Tgt N) hℓ 0 x (T 0 (b, h)) = b ∧ W.ev (Tgt N) hℓ 0 y (T 0 (b, h)) = b ∧
      ∀ q, q ∉ φ.symm '' closedBall 0 1 → q ∉ ψ.symm '' closedBall 0 1 → W.ev (Tgt N) hℓ 0 q (T 0 (b, h)) = 0 := by
  have hx := W.mem_pts_left hD
  have hy := W.mem_pts_right hD
  obtain ⟨T₁, h₁⟩ := exists_pairExt (N := N) hφ hψ hx hy hd h0 hw hwx hwy hℓ
  obtain ⟨C, hC⟩ := EndSystem.exists_nodeConst hφ hψ (EndSystem.isCut_neckCut hx) (EndSystem.isCut_neckCut hy) hℓ (crdE N) hD rfl
  let K : ScOperator (ScBanach.const (Tgt N)) (ScBanach.const (Option (Fin N) → ℝ)) :=
    { lvl := fun _ => (crdE N).toContinuousLinearMap
      incl_comm := fun _ _ => rfl }
  have n0 : (neckCut 0 : ℝ) = 1 := neckCut_eq_one (by rw [norm_zero]; positivity)
  have key : ∀ (b : Tgt N) q (c : ℝ), extFn φ neckCut (fun _ => 1) q + extFn ψ neckCut (fun _ => 1) q = c →
      W.ev (Tgt N) hℓ 0 q ((C.comp K) 0 b) = c • b := fun b q c h => by
    refine (crdE N).injective ((hC 0 (crdE N b) q).trans ?_)
    rw [h, map_smul]
  have e1 : ∀ z ∈ closedBall (0 : ℂ) 1, extFn φ neckCut (fun _ => 1) (φ.symm z) + extFn ψ neckCut (fun _ => 1) (φ.symm z) = neckCut z := fun z hz => by
    rw [extFn_mem (φ.map_target (hφ.target hz)), φ.right_inv (hφ.target hz), mul_one,
      hψ.extFn_eq_zero (EndSystem.isCut_neckCut hy) _ fun h => hψ.off (Set.disjoint_left.1 hd ⟨z, hz, rfl⟩) h, add_zero]
  have e2 : ∀ z ∈ closedBall (0 : ℂ) 1, extFn φ neckCut (fun _ => 1) (ψ.symm z) + extFn ψ neckCut (fun _ => 1) (ψ.symm z) = neckCut z := fun z hz => by
    rw [extFn_mem (ψ.map_target (hψ.target hz)), ψ.right_inv (hψ.target hz), mul_one,
      hφ.extFn_eq_zero (EndSystem.isCut_neckCut hx) _ fun h => hφ.off (Set.disjoint_right.1 hd ⟨z, hz, rfl⟩) h, zero_add]
  have c1 : φ.symm 0 = x := by rw [← hφ.hol.2.1, φ.left_inv hφ.hol.1]
  have c2 : ψ.symm 0 = y := by rw [← hψ.hol.2.1, ψ.left_inv hψ.hol.1]
  have b0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hx' : x ∉ ψ.symm '' closedBall 0 1 := Set.disjoint_left.1 hd ⟨0, b0, c1⟩
  have hy' : y ∉ φ.symm '' closedBall 0 1 := Set.disjoint_right.1 hd ⟨0, b0, c2⟩
  let T : ScOperator ((ScBanach.const (Tgt N)).prod (orbitSc N w h0 hw)) (W.sp (Tgt N) 3 hℓ) := (C.comp K).comp (fstSc _ _) + T₁.comp (sndSc _ _)
  refine ⟨T, fun b h => ?_⟩
  have e : ∀ q, W.ev (Tgt N) hℓ 0 q (T 0 (b, h)) =
      W.ev (Tgt N) hℓ 0 q ((C.comp K) 0 b) + W.ev (Tgt N) hℓ 0 q (T₁ 0 h) := fun q => map_add _ _ _
  refine ⟨fun p hp => ⟨?_, ?_⟩, ?_, ?_, fun q h1 h2 => ?_⟩
  · rw [e, ((h₁ h).1 p hp).1, key b (X.polar φ p) _ (e1 _ (expPolar_mem_ball hp)), neckCut_expPolar, ← smul_add]; rfl
  · rw [e, ((h₁ h).1 p hp).2, key b (X.polar ψ p) _ (e2 _ (expPolar_mem_ball hp)), neckCut_expPolar, ← smul_add]; rfl
  · rw [e, (h₁ h).2 x (Or.inr rfl) (Or.inl hx'), key b x 1 (by have := e1 0 b0; rwa [c1, n0] at this), one_smul, add_zero]
  · rw [e, (h₁ h).2 y (Or.inl hy') (Or.inr rfl), key b y 1 (by have := e2 0 b0; rwa [c2, n0] at this), one_smul, add_zero]
  · rw [e, (h₁ h).2 q (Or.inl h1) (Or.inl h2), key b q 0 (by rw [hφ.extFn_eq_zero (EndSystem.isCut_neckCut hx) _ (hφ.off h1), hψ.extFn_eq_zero (EndSystem.isCut_neckCut hy) _ (hψ.off h2), add_zero]), zero_smul, add_zero]

end PairExt

/-! ## 2. The coretraction at a nodal pair -/

section NodeCo

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (N δ h0 hmono) in
/-- The space of the pairs `(b, h)`: the value at the node and the remainder. -/
abbrev nvSc : ScBanach := (ScBanach.const (Tgt N)).prod (orbitSc N δ h0 hmono)

variable (N δ h0 hmono) in
/-- `(b, h)` in the coordinates of `ℝ × ℝᴺ`. -/
def toNod : ScOperator (nvSc N δ h0 hmono) (nodSc 3 δ h0 hmono (Option (Fin N))) :=
  pairOp (ScOperator.comp { lvl := fun _ => (crdE N).toContinuousLinearMap, incl_comm := fun _ _ => rfl } (fstSc _ _)) ((unswapSc N δ h0 hmono).comp (sndSc _ _))

variable (N δ h0 hmono) in
/-- The inverse of `toNod`. -/
def ofNod : ScOperator (nodSc 3 δ h0 hmono (Option (Fin N))) (nvSc N δ h0 hmono) :=
  pairOp (ScOperator.comp { lvl := fun _ => (crdE N).symm.toContinuousLinearMap, incl_comm := fun _ _ => rfl } (fstSc _ _)) ((swapSc N δ h0 hmono).comp (sndSc _ _))

lemma ofNod_toNod (x : (nvSc N δ h0 hmono) 0) : ofNod N δ h0 hmono 0 (toNod N δ h0 hmono 0 x) = x := Prod.ext ((crdE N).symm_apply_apply _) rfl

lemma toNod_ofNod (x : (nodSc 3 δ h0 hmono (Option (Fin N))) 0) : toNod N δ h0 hmono 0 (ofNod N δ h0 hmono 0 x) = x := Prod.ext ((crdE N).apply_symm_apply _) rfl

/-- **The coretraction at a nodal pair**: `f(a, ⊕_a(b + h))`, `f(a, w) = (β_{-2}(w - [w]) + [w], β_{-2}(w - [w]) + [w])`, for `a ≠ 0`; the identity for `a = 0`. -/
def nodeCo (a : ℂ) (x : (nvSc N δ h0 hmono) 0) : (nvSc N δ h0 hmono) 0 :=
  ofNod N δ h0 hmono 0 (nodProj 3 δ h0 hmono (by norm_num) hβ _ a 0 (toNod N δ h0 hmono 0 x))

lemma nodeCo_zero (x : (nvSc N δ h0 hmono) 0) : nodeCo hβ 0 x = x := by rw [nodeCo, nodProj_zero, ofNod_toNod]

lemma nodeCo_idem {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (nvSc N δ h0 hmono) 0) : nodeCo hβ a (nodeCo hβ a x) = nodeCo hβ a x := by
  rw [nodeCo, nodeCo, toNod_ofNod, nodProj_idem _ hβ (ha.trans_le quarter_le_three)]

/-- `(a, b, h) ↦ f(a, ⊕_a(b + h))` is sc-smooth for `|a| < 1/4`, `a = 0` included. -/
theorem isScSmooth_nodeCo (hδ : 0 < δ 0) {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {a : E 0 → ℂ} {f : E 0 → (nvSc N δ h0 hmono) 0}
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (hf : IsScSmooth U f) (h : ∀ x ∈ U, ‖a x‖ < 1 / 4) : IsScSmooth U fun x => nodeCo hβ (a x) (f x) := by
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) ((toNod N δ h0 hmono).isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)
  have h2 := isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_nodProj 3 δ h0 hmono (by norm_num) hβ (Option (Fin N)) hδ n) ha h1
    fun x hx => mem_ball_zero_iff.2 ((h x hx).trans_le quarter_le_three)
  exact IsScSmooth.comp hU (isScDomain_univ _) ((ofNod N δ h0 hmono).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)

variable {a : ℂ} (h0a : a ≠ 0) (ha : ‖a‖ < 1 / 4) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0)

/-- The glued map in coordinates. -/
def nodeW (a : ℂ) (x : (nvSc N δ h0 hmono) 0) : (finSc 3 δ h0 hmono (Option (Fin N)) a) 0 :=
  nodGlue 3 δ h0 hmono hβ _ a 0 (toNod N δ h0 hmono 0 x)

include h0a ha in
lemma nodeCo_eq (x : (nvSc N δ h0 hmono) 0) : toNod N δ h0 hmono 0 (nodeCo hβ a x) = nodCut 3 δ h0 hmono (by norm_num) hβ _ a 0 (nodeW hβ a x) := by
  rw [nodeCo, toNod_ofNod, nodeW, nodCut_nodGlue _ hβ h0a (ha.trans_le quarter_le_three)]

include h0a ha in
/-- The values of the glued map: `nodeZ`. -/
theorem fnZ_nodeW {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a) (i : Option (Fin N)) :
    fnZ (by norm_num) (nodeW hβ a (b, h)) (⟨p.1, hp, hp'⟩, (p.2 : S¹)) i = crd i (nodeZ β a b h p) := by
  rw [nodeW, fnZ_nodGlue _ hβ h0a (ha.trans_le quarter_le_three)]
  have e1 : upP p = (⟨max p.1 0, mem_Ici.2 (le_max_right _ _)⟩, (p.2 : S¹)) := rfl
  have e2 : 0 ≤ glLength a - p.1 := by linarith
  have e3 : dnP (glLength a - p.1, glTwist a - p.2) = (⟨min (p.1 - glLength a) 0, mem_Iic.2 (min_le_right _ _)⟩, (p.2 : S¹) - (glTwist a : S¹)) := by
    refine Prod.ext ((clampN_of_nonneg e2).trans (Subtype.ext ?_)) ?_
    · exact (neg_sub _ _).trans (min_eq_left (by linarith)).symm
    · change ((-(glTwist a - p.2) : ℝ) : S¹) = _
      rw [neg_sub, AddCircle.coe_sub]
  have hs : 1 - β (p.1 - glLength a / 2) = β (-(p.1 - glLength a / 2)) := by have := hβ.symm (p.1 - glLength a / 2); linarith
  rw [nodeZ, crd_add, crd_smul, crd_smul, crd_nodeX, crd_nodeY, e1, e3, ← hs]
  rfl

include h0a ha in
/-- **The new lower map is the glued map for `s ≤ R/2 + 1`.** -/
theorem nodeX_nodeCo {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a / 2 + 1) :
    nodeX (nodeCo hβ a (b, h)).1 (nodeCo hβ a (b, h)).2 p = nodeZ β a b h p := by
  have hR := three_lt_half h0a ha
  refine crd_ext fun i => ?_
  rw [← fnZ_nodeW hβ h0a ha b h hp (by linarith), crd_nodeX]
  have h1 := congrFun (endX_nodCut_eq (by norm_num) hβ h0a (ha.trans_le quarter_le_three) (nodeW hβ a (b, h)) (⟨p.1, hp, by linarith⟩, (p.2 : S¹)) hp') i
  rw [← nodeCo_eq hβ h0a ha] at h1
  rw [← h1, show upP p = (⟨p.1, hp⟩, (p.2 : S¹)) from Prod.ext (clampP_of_nonneg hp) rfl]
  rfl

include h0a ha in
/-- **The new upper map is the glued map for `s' ≥ -(R/2 + 1)`.** -/
theorem nodeY_nodeCo {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a / 2 + 1) :
    nodeY (nodeCo hβ a (b, h)).1 (nodeCo hβ a (b, h)).2 p = nodeZ β a b h (glLength a - p.1, glTwist a - p.2) := by
  have hR := three_lt_half h0a ha
  refine crd_ext fun i => ?_
  rw [← fnZ_nodeW hβ h0a ha b h (p := (glLength a - p.1, glTwist a - p.2)) (by simp only; linarith) (by simp only; linarith), crd_nodeY]
  have h1 := congrFun (endY_nodCut_eq (by norm_num) hβ h0a (ha.trans_le quarter_le_three) (nodeW hβ a (b, h))
    (⟨glLength a - p.1, by linarith, by linarith⟩, ((glTwist a - p.2 : ℝ) : S¹)) (by simp only; linarith)) i
  rw [← nodeCo_eq hβ h0a ha] at h1
  rw [← h1]
  have e : dnP p = (⟨glLength a - p.1 - glLength a, show glLength a - p.1 - glLength a ≤ 0 by linarith⟩, ((glTwist a - p.2 : ℝ) : S¹) - (glTwist a : S¹)) := by
    refine Prod.ext ((clampN_of_nonneg hp).trans (Subtype.ext ?_)) ?_
    · change -p.1 = _; ring
    · change ((-p.2 : ℝ) : S¹) = _
      rw [← AddCircle.coe_sub]; congr 1; ring
  rw [e]
  rfl

include h0a ha in
/-- **The glued map does not change.** -/
theorem nodeZ_nodeCo {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a) :
    nodeZ β a (nodeCo hβ a (b, h)).1 (nodeCo hβ a (b, h)).2 p = nodeZ β a b h p := by
  refine crd_ext fun i => ?_
  rw [← fnZ_nodeW hβ h0a ha _ _ hp hp', ← fnZ_nodeW hβ h0a ha b h hp hp']
  refine congrFun (congrFun (congrArg _ ?_) _) i
  change nodGlue 3 δ h0 hmono hβ _ a 0 (toNod N δ h0 hmono 0 (nodeCo hβ a (b, h))) = _
  rw [nodeCo_eq hβ h0a ha, nodGlue_nodCut _ hβ h0a (ha.trans_le quarter_le_three)]

include h0a ha in
/-- **The new element depends only on the glued map.** -/
theorem nodeCo_congr {b' : Tgt N} {h' : (orbitSc N δ h0 hmono) 0} (e : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength a → nodeZ β a b h p = nodeZ β a b' h' p) :
    nodeCo hβ a (b, h) = nodeCo hβ a (b', h') := by
  have h1 : nodeW hβ a (b, h) = nodeW hβ a (b', h') := by
    refine fnZ_injective (by norm_num) h0a (ha.trans_le quarter_le_three) 0 (funext fun z => funext fun i => ?_)
    obtain ⟨⟨s, hs⟩, t⟩ := z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    have h2 := fnZ_nodeW hβ h0a ha b h (p := (s, t)) hs.1 hs.2 i
    have h3 := fnZ_nodeW hβ h0a ha b' h' (p := (s, t)) hs.1 hs.2 i
    rw [e (s, t) hs.1 hs.2] at h2
    exact h2.trans h3.symm
  rw [← ofNod_toNod (nodeCo hβ a (b, h)), ← ofNod_toNod (nodeCo hβ a (b', h')), nodeCo_eq hβ h0a ha, nodeCo_eq hβ h0a ha, h1]

include hβ in
/-- For `s ≤ R/2 - 1` the glued map is `u^x`. -/
lemma nodeZ_low {p : ℝ × ℝ} (hp : p.1 ≤ glLength a / 2 - 1) : nodeZ β a b h p = nodeX b h p := by
  rw [nodeZ, hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]

include hβ in
/-- For `s ≥ R/2 + 1` the glued map is `u^y`. -/
lemma nodeZ_up {p : ℝ × ℝ} (hp : p.1 ≤ glLength a / 2 - 1) : nodeZ β a b h (glLength a - p.1, glTwist a - p.2) = nodeY b h p := by
  rw [nodeZ, hβ.zero_of_ge (by simp only; linarith), hβ.one_of_le _ (by simp only; linarith), one_smul, zero_smul, zero_add]
  simp only [sub_sub_cancel]

end NodeCo

/-! ## 3. The coretraction at an interface pair -/

section IfaceCo

variable {N : ℕ} {o : WOrbitRN N} {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {A : AveragingCoordinate (orbitLoop hγ₀)} {ε : ℝ} (hε : A.GoodRadius ε)

lemma stdEnd_eq_stdP (P : W4) (p : ℝ × ℝ) (hp : 0 ≤ p.1) : stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p = stdP o.T (orbitLoop hγ₀) o.k P (upP p) := by
  refine Prod.ext ?_ ?_
  · change o.T * p.1 + P.1 = o.T * max p.1 0 + P.1
    rw [max_eq_left hp]
  · change γ₀ (((o.k : ℤ) * p.2 + P.2.2.1 : ℝ) : S¹) = γ₀ ((o.k : ℤ) • (p.2 : S¹) + (P.2.2.1 : S¹))
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]

lemma stdEnd_eq_stdN (P : W4) (p : ℝ × ℝ) (hp : 0 ≤ p.1) : stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) P.2.1 (P.2.2.1 + o.k * P.2.2.2) p =
    stdN o.T (orbitLoop hγ₀) o.k P (dnP p) := by
  refine Prod.ext ?_ ?_
  · change -o.T * p.1 + P.2.1 = o.T * -max p.1 0 + P.2.1
    rw [max_eq_left hp]; ring
  · change γ₀ ((((-(o.k : ℤ) : ℤ) : ℝ) * p.2 + (P.2.2.1 + o.k * P.2.2.2) : ℝ) : S¹) =
      γ₀ ((o.k : ℤ) • ((-p.2 : ℝ) : S¹) + (P.2.2.1 : S¹) + (o.k : ℤ) • (P.2.2.2 : S¹))
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, ← AddCircle.coe_add]
    refine congrArg (fun x : ℝ => γ₀ (x : S¹)) ?_
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast]; ring

lemma ifX_eq (P : W4) (h : (WeightedOrbit.sc o) 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ifX o γ₀ P h p = stdP o.T (orbitLoop hγ₀) o.k P (upP p) + valP h (upP p) := by rw [ifX, stdEnd_eq_stdP hγ₀ P p hp]

lemma ifY_eq (P : W4) (h : (WeightedOrbit.sc o) 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ifY o γ₀ P h p = stdN o.T (orbitLoop hγ₀) o.k P (dnP p) + valN h (dnP p) := by rw [ifY, stdEnd_eq_stdN hγ₀ P p hp]

lemma lowPt_upP {R ϑ : ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ R) (hz : (upP p).1.1 ≤ R) : lowPt R (ϑ : S¹) (upP p) hz = dnP (R - p.1, ϑ - p.2) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change max p.1 0 - R = -max (R - p.1) 0
    rw [max_eq_left hp, max_eq_left (by linarith)]; ring
  · change (p.2 : S¹) - (ϑ : S¹) = ((-(ϑ - p.2) : ℝ) : S¹)
    rw [← AddCircle.coe_sub]; congr 1; ring

include hβ in
/-- The element on the neck is the glued map of the coretraction formula. -/
theorem ifNeck_eq_gluedMap (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P)))
    (hz : (upP p).1.1 ≤ glLength (coreGl o.T (r, P))) :
    ifNeck β o γ₀ r P h p = gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k (coreGl o.T (r, P)) P h (upP p) hz := by
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  have e' : glLength (coreGl o.T (r, P)) = glLength (parGl o.T (r, P)) := rfl
  rw [ifNeck, gluedMap, ifX_eq hγ₀ P h hp, ifY_eq hγ₀ P h (p := (_, _)) (by simp only; linarith),
    show lowPt (glLength (coreGl o.T (r, P))) (glTwist (coreGl o.T (r, P)) : S¹) (upP p) hz =
      dnP (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2) from lowPt_upP hp hp' hz, e, e']
  refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
  exact Prod.ext (add_comm _ _) (zero_add _).symm

/-- The new element `(P', h')`. -/
def ifCo (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : W4 × (WeightedOrbit.sc o) 0 := ((coreO hγ₀ hβ hε ((r, P), h)).1.2, (coreO hγ₀ hβ hε ((r, P), h)).2)

lemma ifCo_zero (P : W4) (h : (WeightedOrbit.sc o) 0) : ifCo hγ₀ hβ hε 0 P h = (P, h) := by
  rw [ifCo, coreO, coreMap_of_zero]

lemma coreO_eq (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : coreO hγ₀ hβ hε ((r, P), h) = ((r, (ifCo hγ₀ hβ hε r P h).1), (ifCo hγ₀ hβ hε r P h).2) := rfl

lemma parGl_ifCo (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : parGl o.T (r, (ifCo hγ₀ hβ hε r P h).1) = parGl o.T (r, P) :=
  coreGl_coreMap hβ (contDiff_orbitLoop hγ₀) hε o.k o.T ((r, P), h)

/-- `c^y - c^x` and `ϑ` do not change. -/
lemma ifCo_diff (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : (ifCo hγ₀ hβ hε r P h).1.2.1 - (ifCo hγ₀ hβ hε r P h).1.1 = P.2.1 - P.1 := add_sub_add_right_eq_sub _ _ _

lemma ifCo_angle (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : (ifCo hγ₀ hβ hε r P h).1.2.2.2 = P.2.2.2 := rfl

variable {r : ℝ} (hr : 0 < r) {P : W4} (hP : (r, P) ∈ corePar o.T) (h : (WeightedOrbit.sc o) 0)

include hr hP in
/-- **The glued map does not change.** -/
theorem ifNeck_ifCo {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P))) :
    ifNeck β o γ₀ r (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 p = ifNeck β o γ₀ r P h p := by
  have hz : (upP p).1.1 ≤ glLength (coreGl o.T (r, P)) := (max_eq_left hp).le.trans hp'
  have ea := parGl_ifCo hγ₀ hβ hε r P h
  have hp2 : p.1 ≤ glLength (parGl o.T (r, (ifCo hγ₀ hβ hε r P h).1)) := by rwa [ea]
  have hz2 : (upP p).1.1 ≤ glLength (coreGl o.T (r, (ifCo hγ₀ hβ hε r P h).1)) := (max_eq_left hp).le.trans hp2
  rw [ifNeck_eq_gluedMap hγ₀ hβ r P h hp hp' hz, ifNeck_eq_gluedMap hγ₀ hβ r _ _ hp hp2 hz2,
    ← gluedMap_coreMap hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos hr hP h (upP p) hz]
  have key : ∀ (a : ℂ) (_ : a = coreGl o.T (r, P)) (hz' : (upP p).1.1 ≤ glLength a), gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k a (ifCo hγ₀ hβ hε r P h).1
      (ifCo hγ₀ hβ hε r P h).2 (upP p) hz' = gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k (coreGl o.T (r, P)) (ifCo hγ₀ hβ hε r P h).1
      (ifCo hγ₀ hβ hε r P h).2 (upP p) hz := by
    rintro _ rfl _; rfl
  exact key _ ea hz2

include hr hP in
/-- **The new lower map is the glued map for `s ≤ R/2 + 1`.** -/
theorem ifX_ifCo {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P)) / 2 + 1) :
    ifX o γ₀ (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 p = ifNeck β o γ₀ r P h p := by
  obtain ⟨ha0, had⟩ := coreGl_adapted o.T_pos hr hP
  have hR : 3 < glLength (parGl o.T (r, P)) / 2 := three_lt_half ha0 hP.2
  have hp1 : p.1 ≤ glLength (parGl o.T (r, P)) := by linarith
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  have hz : (upP p).1.1 ≤ glLength (coreGl o.T (r, P)) := e.le.trans hp1
  rw [ifNeck_eq_gluedMap hγ₀ hβ r P h hp hp1 hz, gluedMap_eq hβ _ had, ifX_eq hγ₀ _ _ hp]
  have h1 := valP_coreVal hβ (contDiff_orbitLoop hγ₀) hε o.k (a := coreGl o.T (r, P)) (p := P) ha0 hP.2 h o.T (upP p)
  rw [dif_pos hz, hβ.one_of_le _ (by rw [e]; change _ - glLength (parGl o.T (r, P)) / 2 - 2 ≤ _; linarith), one_smul] at h1
  refine (congrArg₂ (· + ·) rfl h1).trans ?_
  change stdP o.T (orbitLoop hγ₀) o.k (avgPar hε o.k (coreGl o.T (r, P)) P h) (upP p) + _ = _
  abel

include hr hP in
/-- **The new upper map is the glued map for `s' ≥ -(R/2 + 1)`.** -/
theorem ifY_ifCo {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P)) / 2 + 1) :
    tShift (expProfile r) (ifY o γ₀ (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 p) =
      ifNeck β o γ₀ r P h (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2) := by
  obtain ⟨ha0, had⟩ := coreGl_adapted o.T_pos hr hP
  have hR : 3 < glLength (parGl o.T (r, P)) / 2 := three_lt_half ha0 hP.2
  set q : ℝ × ℝ := (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2) with hq
  have hq0 : 0 ≤ q.1 := by rw [hq]; simp only; linarith
  have hq1 : q.1 ≤ glLength (parGl o.T (r, P)) := by rw [hq]; simp only; linarith
  have e : (upP q).1.1 = q.1 := max_eq_left hq0
  have hz : (upP q).1.1 ≤ glLength (coreGl o.T (r, P)) := e.le.trans hq1
  have e1 : lowPt (glLength (coreGl o.T (r, P))) (glTwist (coreGl o.T (r, P)) : S¹) (upP q) hz = dnP p := by
    refine (lowPt_upP hq0 hq1 hz).trans (congrArg dnP ?_)
    exact Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)
  have ep : (dnP p).1.1 = -p.1 := congrArg Neg.neg (max_eq_left hp)
  have hz' : -glLength (coreGl o.T (r, P)) ≤ (dnP p).1.1 := by rw [ep]; change -glLength (parGl o.T (r, P)) ≤ _; linarith
  have e2 : upPt (glLength (coreGl o.T (r, P))) (glTwist (coreGl o.T (r, P)) : S¹) (dnP p) hz' = upP q := by
    have := upPt_lowPt (ϑ := (glTwist (coreGl o.T (r, P)) : S¹)) hz (by rw [e1]; exact hz')
    simpa only [e1] using this
  have h1 := valN_coreVal hβ (contDiff_orbitLoop hγ₀) hε o.k (a := coreGl o.T (r, P)) (p := P) ha0 hP.2 h o.T (dnP p)
  rw [dif_pos hz', hβ.one_of_le _ (by rw [ep]; change - -p.1 - glLength (parGl o.T (r, P)) / 2 - 2 ≤ _; linarith), one_smul] at h1
  simp only [e2] at h1
  have h2 := stdN_lowPt (γ := orbitLoop hγ₀) (o.k : ℤ) had (upP q) hz
  rw [e1] at h2
  rw [ifNeck_eq_gluedMap hγ₀ hβ r P h hq0 hq1 hz, gluedMap_eq hβ _ had, ifY_eq hγ₀ _ _ hp, ← h2]
  have h3 : stdN o.T (orbitLoop hγ₀) o.k (ifCo hγ₀ hβ hε r P h).1 (dnP p) + valN (ifCo hγ₀ hβ hε r P h).2 (dnP p) =
      stdN o.T (orbitLoop hγ₀) o.k P (dnP p) + glueVal β (coreGl o.T (r, P)) h (upP q) hz := by
    refine (congrArg₂ (· + ·) rfl h1).trans ?_
    change stdN o.T (orbitLoop hγ₀) o.k (avgPar hε o.k (coreGl o.T (r, P)) P h) (dnP p) + _ = _
    abel
  rw [h3]
  exact Prod.ext (by simp only [tShift, Prod.fst_add]; ring) (by simp only [tShift, Prod.snd_add]; abel)

include hβ in
/-- For `s ≤ R/2 - 1` the element on the neck is `ũ^x`. -/
lemma ifNeck_low (r : ℝ) (P : W4) {p : ℝ × ℝ} (hp : p.1 ≤ glLength (parGl o.T (r, P)) / 2 - 1) : ifNeck β o γ₀ r P h p = ifX o γ₀ P h p := by
  rw [ifNeck, hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]

include hβ in
/-- For `s ≥ R/2 + 1` the element on the neck is `φ(r) ∗ ũ^y`. -/
lemma ifNeck_up (r : ℝ) (P : W4) {p : ℝ × ℝ} (hp : p.1 ≤ glLength (parGl o.T (r, P)) / 2 - 1) :
    ifNeck β o γ₀ r P h (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2) = tShift (expProfile r) (ifY o γ₀ P h p) := by
  rw [ifNeck, hβ.zero_of_ge (by simp only; linarith), hβ.one_of_le _ (by simp only; linarith), one_smul, zero_smul, zero_add]
  simp only [sub_sub_cancel]

/-- **The new element depends only on the glued map**: `(P', h')` is determined, `m` and `ϑ` modulo `ℤ`. -/
theorem ifCo_congr {r : ℝ} (hr : 0 < r) {P P₂ : W4} {h h₂ : (WeightedOrbit.sc o) 0} (hx : ((r, P), h) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε)
    (hx₂ : ((r, P₂), h₂) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε) (ea : parGl o.T (r, P₂) = parGl o.T (r, P))
    (e : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (parGl o.T (r, P)) → ifNeck β o γ₀ r P h p = ifNeck β o γ₀ r P₂ h₂ p) :
    (ifCo hγ₀ hβ hε r P₂ h₂).2 = (ifCo hγ₀ hβ hε r P h).2 ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      ifX o γ₀ (ifCo hγ₀ hβ hε r P₂ h₂).1 (ifCo hγ₀ hβ hε r P₂ h₂).2 p = ifX o γ₀ (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 p ∧
      ifY o γ₀ (ifCo hγ₀ hβ hε r P₂ h₂).1 (ifCo hγ₀ hβ hε r P₂ h₂).2 p = ifY o γ₀ (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 p := by
  obtain ⟨h1, h2⟩ := coreMap_congr_glued hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos hr hx hx₂ ea fun z hz => by
    obtain ⟨p, hp, rfl, hpz⟩ := exists_upP z
    have hp' : p.1 ≤ glLength (parGl o.T (r, P)) := hpz.le.trans hz
    have hz2 : (upP p).1.1 ≤ glLength (coreGl o.T (r, P₂)) := by change _ ≤ glLength (parGl o.T (r, P₂)); rw [ea]; exact hz
    rw [← ifNeck_eq_gluedMap hγ₀ hβ r P h hp hp' hz, e p hp hp', ifNeck_eq_gluedMap hγ₀ hβ r P₂ h₂ hp (by rwa [ea]) hz2]
    have key : ∀ (a : ℂ) (_ : a = coreGl o.T (r, P)) (hz' : (upP p).1.1 ≤ glLength a), gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k a P₂ h₂ (upP p) hz' =
        gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k (coreGl o.T (r, P)) P₂ h₂ (upP p) hz := by
      rintro _ rfl _; rfl
    exact key _ ea hz2
  have h2' : (ifCo hγ₀ hβ hε r P₂ h₂).2 = (ifCo hγ₀ hβ hε r P h).2 := h2
  refine ⟨h2', fun p hp => ⟨?_, ?_⟩⟩
  · rw [ifX_eq hγ₀ _ _ hp, ifX_eq hγ₀ _ _ hp, h2']
    refine congrArg₂ (· + ·) ((stdP_rot (γ := orbitLoop hγ₀) o.k o.T h1 (upP p)).trans ?_) rfl
    rw [add_zero]; rfl
  · rw [ifY_eq hγ₀ _ _ hp, ifY_eq hγ₀ _ _ hp, h2']
    refine congrArg₂ (· + ·) ((stdN_rot (γ := orbitLoop hγ₀) o.k o.T h1 (dnP p)).trans ?_) rfl
    rw [neg_zero, add_zero]; rfl

end IfaceCo

end SFT
