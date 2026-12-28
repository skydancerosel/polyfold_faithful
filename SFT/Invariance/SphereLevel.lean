import SFT.Invariance.SpherePatch

/-!
# The replacement of the marked sphere at its level

Let `C` be an open and closed set without punctures and nodal points on the floor `i`, which contains the anchors of this floor and no anchors of the other floors. The map `replL q` replaces the values on `C` by `(ℓ_i(ũ), q)`, where `ℓ_i(ũ)` is the level of the floor `i`. It does not change the levels.

* **`isScSmooth_replL`**; `anchorLevel_replL`, `replL_replL`.
* **`tgt_replL`, `levelRetr_replL`, `kap_replL`**: it commutes with the retraction `P` onto the maps with values in `ℝ × Q`, with the retraction onto the maps with given levels, and with the retraction onto the solutions of the constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {C : Set (NodedSurface.sigma Y).S}

/-- **An open and closed set on the floor `i`** without punctures and nodal points, which contains the anchors of this floor and no other anchors. -/
structure IsLevelPart (hB : B.IsBuilding 3 (δ.δ 0).δ) (A : Anchors B) (C : Set (NodedSurface.sigma Y).S) (i : Fin (B.top + 1)) : Prop where
  free : IsFreePart B C
  floor : ∀ x ∈ C, flo hB x = i
  anchor : ∀ x ∈ A.Υ i, x ∈ C

variable {hB : B.IsBuilding 3 (δ.δ 0).δ} {A : Anchors B} {i : Fin (B.top + 1)} (hC : IsLevelPart hB A C i)

include hC in
theorem IsLevelPart.notMem {j : Fin (B.top + 1)} (hj : j ≠ i) : ∀ x ∈ A.Υ j, x ∉ C := fun x hx hxC => hj (Fin.ext ((A.floor j x hx).symm.trans (congrArg Fin.val (hC.floor x hxC))))

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N)

/-- **The map with the values `(ℓ_i(ũ), q)` on `C`.** -/
def replL (q : Q) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 := replV hC.free hB (anchorLevel 𝔅 L hB A v i, L.emb q) v

@[simp] theorem par_replL (q : Q) (v : (ZSp δ hB N) 0) : ZSp.par (replL hC 𝔅 L q v) = ZSp.par v := rfl

theorem mapOf_replL_mem (q : Q) (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∈ C) : mapOf δ 𝔅 L hB (replL hC 𝔅 L q v) y = (anchorLevel 𝔅 L hB A v i, L.emb q) := mapOf_replV_mem hC.free hB 𝔅 L _ v hy
theorem mapOf_replL_notMem (q : Q) (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ C) : mapOf δ 𝔅 L hB (replL hC 𝔅 L q v) y = mapOf δ 𝔅 L hB v y := mapOf_replV_notMem hC.free hB 𝔅 L _ v hy

theorem anchorLevel_replL (q : Q) (v : (ZSp δ hB N) 0) : anchorLevel 𝔅 L hB A (replL hC 𝔅 L q v) = anchorLevel 𝔅 L hB A v := funext fun j => by
  by_cases hj : j = i
  · subst hj; exact anchorLevel_replV_mem hC.free hB hC.anchor _ v
  · exact anchorLevel_replV_notMem hC.free hB (hC.notMem hj) _ v

/-- The last value counts. -/
theorem replL_replL (q q' : Q) (v : (ZSp δ hB N) 0) : replL hC 𝔅 L q (replL hC 𝔅 L q' v) = replL hC 𝔅 L q v := by
  rw [replL, anchorLevel_replL]; exact replV_replV hC.free hB _ _ v

theorem replL_eq_self {q : Q} {v : (ZSp δ hB N) 0} (h : ∀ y ∈ C, mapOf δ 𝔅 L hB v y = (anchorLevel 𝔅 L hB A v i, L.emb q)) : replL hC 𝔅 L q v = v := replV_eq_self hC.free hB 𝔅 L h

/-- **The map is sc-smooth.** -/
theorem isScSmooth_replL (q : Q) : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ (replL hC 𝔅 L q) := by
  classical
  let _ := hB.fintypeFree
  have hu := isScDomain_univ (ZSp δ hB N)
  set S := (endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2) with hS
  obtain ⟨T, hT⟩ := exists_shiftOp 𝔅 L hB
  set K := (hC.free.exists_cutOp hB (ℝ × RN N)).choose with hK
  have hKs := (hC.free.exists_cutOp hB (ℝ × RN N)).choose_spec
  have h0 := isScSmooth_replV hC.free hB ((0 : ℝ), L.emb q)
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (Fin (B.top + 1) → ℝ)) univ fun v => anchorLevel 𝔅 L hB A v := isScSmooth_anchorLevel 𝔅 L hB A
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := S) univ fun v => T 0 (anchorLevel 𝔅 L hB A v) := IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
  have h3 : IsScSmooth (E := ZSp δ hB N) (F := S) univ fun v => K 0 (T 0 (anchorLevel 𝔅 L hB A v)) := IsScSmooth.comp hu (isScDomain_univ _) (K.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  have h4 : IsScSmooth (E := ZSp δ hB N) (F := S) univ fun v => T 0 (anchorLevel 𝔅 L hB A v) - K 0 (T 0 (anchorLevel 𝔅 L hB A v)) := h2.sub hu h3
  have h5 : IsScSmooth (E := ZSp δ hB N) (F := S) univ fun v => ZSp.rest (replV hC.free hB ((0 : ℝ), L.emb q) v) := IsScSmooth.comp hu hu ((ScBanach.prodSndOp (ScBanach.const (NPar B)) S).isScSmooth hu) h0 (mapsTo_univ _ _)
  have h6 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ ZSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) S).isScSmooth hu
  have h7 : replL hC 𝔅 L q = fun v => (ZSp.mk (ZSp.par v) (ZSp.rest (replV hC.free hB ((0 : ℝ), L.emb q) v) + (T 0 (anchorLevel 𝔅 L hB A v) - K 0 (T 0 (anchorLevel 𝔅 L hB A v)))) : (ZSp δ hB N) 0) := by
    funext v
    refine ZSp.ext rfl (EndSystem.ev_injective fun y => ?_)
    refine (ev_replV hC.free hB _ v y).trans (Eq.trans ?_ (map_add _ _ _).symm)
    rw [ev_replV, map_sub, hKs, hT]
    by_cases hy : y ∈ C
    · have hyp : y ∉ B.punct := hC.free.punct y hy
      have h8 := shiftCorr_apply hB 𝔅 L hyp (anchorLevel 𝔅 L hB A v) 0
      rw [hC.free.stdMap_eq_zero 𝔅 L _ hy, hC.free.stdMap_eq_zero 𝔅 L _ hy, hC.floor y hy] at h8
      rw [if_pos hy, if_pos hy, if_pos hy, h8]
      simp
    · rw [if_neg hy, if_neg hy, if_neg hy, one_smul, sub_self, add_zero]
  rw [h7]
  exact IsScSmooth.scPair hu h6 (h5.add hu h4)

variable {𝔅 L}

/-- **It commutes with the retraction `P`.** -/
theorem tgt_replL (hA : AnchorsOffAll 𝔅 A) {β : ℝ → ℝ} {hβ : IsCutoff β} {R : TargetProj L} (q : Q) (x : (GSp δ hB N) 0) :
    tgt hβ 𝔅 R hB ((x.1, x.2.1, replL hC 𝔅 L q x.2.2) : (GSp δ hB N) 0) = (x.1, x.2.1, replL hC 𝔅 L q (tgt hβ 𝔅 R hB x).2.2) := by
  rw [replL, replL, tgt_replV, anchorLevel_tgt hA]

/-- **It commutes with the shifts of the floors.** -/
theorem zShift_replL (c : Fin (B.top + 1) → ℝ) (q : Q) (v : (ZSp δ hB N) 0) : zShift 𝔅 L hB c (replL hC 𝔅 L q v) = replL hC 𝔅 L q (zShift 𝔅 L hB c v) := by
  have e1 : ∀ w : (ZSp δ hB N) 0, ZSp.par (zShift 𝔅 L hB c w) = shiftPar hB c (ZSp.par w) := fun w => by unfold zShift; exact ZSp.par_mk _ _
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) ((e1 _).trans (e1 v).symm) fun y hy => ?_
  rw [mapOf_zShift 𝔅 L hB c _ hy]
  by_cases hyC : y ∈ C
  · rw [mapOf_replL_mem hC 𝔅 L q _ hyC, mapOf_replL_mem hC 𝔅 L q _ hyC, anchorLevel_zShift, hC.floor y hyC]
    simp
  · rw [mapOf_replL_notMem hC 𝔅 L q _ hyC, mapOf_replL_notMem hC 𝔅 L q _ hyC, mapOf_zShift 𝔅 L hB c _ hy]

/-- **It commutes with the retraction onto the maps with given levels.** -/
theorem levelRetr_replL [Fintype I] (lam : Fin (B.top + 1) → ℝ) (q : Q) (v : (ZSp δ hB N) 0) : levelRetr 𝔅 L hB A lam (replL hC 𝔅 L q v) = replL hC 𝔅 L q (levelRetr 𝔅 L hB A lam v) := by
  rw [levelRetr, anchorLevel_replL, zShift_replL]; rfl

variable {ℛ : RN N → RN N} {K : Constraints (E := E) 𝔅 A L.emb ℛ} {hK : ∀ z ∈ K.pts, z ∉ C}

theorem Constraints.mem_dom_replL (q : Q) {v : (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) : replL hC 𝔅 L q v ∈ (K.cut hC.free.clopen hK).dom L hB :=
  Constraints.mem_dom_replV hC.free (anchorLevel_replL hC 𝔅 L q v) hv

theorem Constraints.mem_dom_replL' (q : Q) {v : (ZSp δ hB N) 0} (hv : v ∈ (K.cut hC.free.clopen hK).dom L hB) : replL hC 𝔅 L q v ∈ (K.cut hC.free.clopen hK).dom L hB :=
  Constraints.mem_dom_replV' hC.free (anchorLevel_replL hC 𝔅 L q v) hv

theorem Constraints.sat_replL (q : Q) (hK : ∀ z ∈ K.pts, z ∉ C) {v : (ZSp δ hB N) 0} (hv : K.Sat L hB v) : K.Sat L hB (replL hC 𝔅 L q v) := Constraints.sat_replV hC.free (anchorLevel_replL hC 𝔅 L q v) hK hv

private theorem kap_replL_aux {K₁ K₂ : Constraints (E := E) 𝔅 A L.emb ℛ} (hp : K₂.pts = K₁.pts) (ht : K₂.type = K₁.type) (hz : ∀ z ∈ K₁.pts, z ∉ C) (h1 : ∀ z, ∀ x ∉ C, K₂.χ z x = K₁.χ z x)
    (h2 : ∀ z, ∀ x ∈ tsupport (K₂.χ z), x ∉ C) (q : Q) {v : (ZSp δ hB N) 0} (hv : v ∈ K₁.dom L hB) (hv' : replL hC 𝔅 L q v ∈ K₂.dom L hB) :
    K₂.kap L hB (replL hC 𝔅 L q v) = replL hC 𝔅 L q (K₁.kap L hB v) := by
  have hs : ∀ z, ∀ x ∉ C, x ∈ tsupport (K₂.χ z) ↔ x ∈ tsupport (K₁.χ z) := fun z x hx => by
    have h3 : K₂.χ z =ᶠ[𝓝 x] K₁.χ z := by filter_upwards [hC.free.clopen.compl.isOpen.mem_nhds hx] with y hy using h1 z y hy
    rw [tsupport, tsupport, mem_closure_iff_frequently, mem_closure_iff_frequently]
    exact frequently_congr (h3.mono fun y hy => by rw [mem_support, mem_support, hy])
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) rfl fun x _ => ?_
  by_cases hxC : x ∈ C
  · rw [Constraints.mapOf_kap_off hv' fun z _ h => h2 z x h hxC, mapOf_replL_mem hC 𝔅 L q _ hxC, mapOf_replL_mem hC 𝔅 L q _ hxC, Constraints.anchorLevel_kap hv]
  · rw [mapOf_replL_notMem hC 𝔅 L q (K₁.kap L hB v) hxC]
    by_cases hx : ∃ z ∈ K₁.pts, x ∈ tsupport (K₁.χ z)
    · obtain ⟨z, hzp, hx⟩ := hx
      rw [Constraints.mapOf_kap hv' (hp ▸ hzp) ((hs z x hxC).2 hx), Constraints.mapOf_kap hv hzp hx, mapOf_replL_notMem hC 𝔅 L q _ hxC, mapOf_replL_notMem hC 𝔅 L q _ (hz z hzp), anchorLevel_replL, h1 z x hxC, ht]
    · push Not at hx
      rw [Constraints.mapOf_kap_off hv hx, Constraints.mapOf_kap_off hv' (fun z hzp h => hx z (hp ▸ hzp) ((hs z x hxC).1 h)), mapOf_replL_notMem hC 𝔅 L q _ hxC]

/-- **It commutes with the retraction onto the solutions of the constraints.** -/
theorem Constraints.kap_replL (q : Q) {v : (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) : (K.cut hC.free.clopen hK).kap L hB (replL hC 𝔅 L q v) = replL hC 𝔅 L q (K.kap L hB v) :=
  kap_replL_aux hC (K₁ := K) (K₂ := K.cut hC.free.clopen hK) rfl rfl hK (fun _ _ hx => Constraints.cut_χ hx) (fun _ _ hx => (Constraints.cut_support hx).1) q hv (Constraints.mem_dom_replL hC q hv)

/-- The same for the cut constraints. -/
theorem Constraints.kap_replL' (q : Q) {v : (ZSp δ hB N) 0} (hv : v ∈ (K.cut hC.free.clopen hK).dom L hB) : (K.cut hC.free.clopen hK).kap L hB (replL hC 𝔅 L q v) = replL hC 𝔅 L q ((K.cut hC.free.clopen hK).kap L hB v) :=
  kap_replL_aux hC (K₁ := K.cut hC.free.clopen hK) (K₂ := K.cut hC.free.clopen hK) rfl rfl hK (fun _ _ _ => rfl) (fun _ _ hx => (Constraints.cut_support hx).1) q hv (Constraints.mem_dom_replL' hC q hv)

end SFT
