import SFT.Building.TargetRetraction

/-!
# The constraints and the retraction of the gluing commute

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 8.4; blueprint for the stable buildings, 8.3.

`τ` and `P = τ ∘ (Id × ℛ)_* ∘ τ` change a map only on the discs at the punctures and the nodal points, up to `Id × ℛ`; `κ` changes a map only on the supports of the cut-offs `χ_z`,
and these are off the discs. So they commute.

* `EqOnDiscs.tauOpen`, `EqOnDiscs.mapOf_tauV`: the domain of `τ` and the change of the map by `τ` depend only on `(r, a)`, on the parameters and on the map on the discs.
* **`kap_tau`**: `κ ∘ τ = τ ∘ κ`; `kap_push`: `κ ∘ (Id × ℛ)_* = (Id × ℛ)_* ∘ κ`; **`kap_tgt`**: `κ ∘ P = P ∘ κ`.
* **`anchorLevel_tgt`**: `ℓ ∘ P = ℓ`; the equality `ℓ ∘ κ = ℓ` is `Constraints.anchorLevel_kap`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Neck

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. `τ` depends only on the map on the discs -/

section Congr

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}

variable (𝔅 L hB) in
/-- Two maps with the same parameters and the same values on the discs at the points of the pairs. -/
def EqOnDiscs (v v' : (ZSp δ hB N) 0) : Prop :=
  ZSp.par v' = ZSp.par v ∧ ∀ q, ∀ y ∈ 𝔅.disc (pairPt (B := B) q), mapOf δ 𝔅 L hB v' y = mapOf δ 𝔅 L hB v y

variable {v v' : (ZSp δ hB N) 0} (h : EqOnDiscs 𝔅 L hB v v') {x : (GSp δ hB N) 0}

include h

theorem EqOnDiscs.ifaceH (z : IfacePair B) : ifaceH 𝔅 L hB z v' = ifaceH 𝔅 L hB z v := by
  refine val_ext (funext fun y => ?_) (funext fun y => ?_)
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP y
    have h1 := (mapOf_lower 𝔅 L z v' hp).symm.trans ((h.2 (.inl z, false) _ (polar_mem_disc _ hp)).trans (mapOf_lower 𝔅 L z v hp))
    rw [h.1] at h1
    exact add_left_cancel h1
  · obtain ⟨p, hp, rfl, -⟩ := exists_dnP y
    have h1 := (mapOf_upper 𝔅 L z v' hp).symm.trans ((h.2 (.inl z, true) _ (polar_mem_disc _ hp)).trans (mapOf_upper 𝔅 L z v hp))
    rw [h.1] at h1
    exact add_left_cancel h1

theorem EqOnDiscs.ndIn (hv : x.2.2 = v) (e : FloorNode B) : ndIn 𝔅 L hB e ((x.1, x.2.1, v') : (GSp δ hB N) 0) = ndIn 𝔅 L hB e x := by
  subst hv
  have hc : mapOf δ 𝔅 L hB v' (nodeL e) = mapOf δ 𝔅 L hB x.2.2 (nodeL e) := h.2 (.inr e, false) _ (𝔅.mem_disc (pairPt_mem (.inr e, false)))
  refine Prod.ext hc (val_ext (funext fun y => ?_) (funext fun y => ?_))
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP y
    have h1 := (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) v' hp).symm.trans
      ((h.2 (.inr e, false) _ (polar_mem_disc _ hp)).trans (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp))
    rw [hc] at h1
    exact add_left_cancel h1
  · obtain ⟨p, hp, rfl, -⟩ := exists_dnP y
    have h1 := (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) v' hp).symm.trans
      ((h.2 (.inr e, true) _ (polar_mem_disc _ hp)).trans (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp))
    rw [hc] at h1
    exact add_left_cancel h1

theorem EqOnDiscs.ifOut (hv : x.2.2 = v) (z : IfacePair B) : ifOut hβ 𝔅 L hB z ((x.1, x.2.1, v') : (GSp δ hB N) 0) = ifOut hβ 𝔅 L hB z x := by
  subst hv
  simp only [SFT.ifOut, h.ifaceH z, ifPar, h.1]

/-- **The domain of `τ`** depends only on `(r, a)`, the parameters and the map on the discs. -/
theorem EqOnDiscs.tauOpen (hv : x.2.2 = v) (hx : x ∈ tauOpen hβ 𝔅 L hB) : ((x.1, x.2.1, v') : (GSp δ hB N) 0) ∈ tauOpen hβ 𝔅 L hB := by
  subst hv
  refine ⟨⟨hx.1.1, hx.1.2.1, fun z => ?_⟩, hx.2.1, fun z => ?_⟩
  · have := hx.1.2.2 z
    rwa [ifPar, ← h.1] at this
  · have := hx.2.2 z
    rwa [ifIn, ifPar, ← h.1, ← h.ifaceH z] at this

theorem EqOnDiscs.par_tauV (hv : x.2.2 = v) : ZSp.par (tauV hβ 𝔅 L hB ((x.1, x.2.1, v') : (GSp δ hB N) 0)) = ZSp.par (tauV hβ 𝔅 L hB x) := by
  rw [SFT.par_tauV, SFT.par_tauV]
  refine Prod.ext (funext fun z => congrArg Prod.fst (h.ifOut hv z)) ?_
  exact (congrArg (fun m : NPar B => m.2) h.1).trans (congrArg (fun w => (ZSp.par w).2) hv.symm)

/-- **The change of the map by `τ`** depends only on `(r, a)`, the parameters and the map on the discs. -/
theorem EqOnDiscs.mapOf_tauV (hv : x.2.2 = v) (y : (NodedSurface.sigma Y).S) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB ((x.1, x.2.1, v') : (GSp δ hB N) 0)) y - mapOf δ 𝔅 L hB v' y = mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) y - mapOf δ 𝔅 L hB v y := by
  let _ := hB.fintypeFree
  have e1 : ∀ w : (GSp δ hB N) 0, mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB w) y - mapOf δ 𝔅 L hB w.2.2 y =
      ∑ z, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extIf 𝔅 hB L z 0 ((SFT.ifOut hβ 𝔅 L hB z w).2 - SFT.ifaceH 𝔅 L hB z w.2.2)) +
      ∑ e, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extNd N 𝔅 hB e 0 (ndOut hβ 𝔅 L hB e w - SFT.ndIn 𝔅 L hB e w)) +
      (stdMap 𝔅 L (ZSp.par (tauV hβ 𝔅 L hB w)) y - stdMap 𝔅 L (ZSp.par w.2.2) y) := fun w => by
    rw [mapOf_tau, mapOf_eq hB w.2.2]; abel
  have e2 := e1 (x.1, x.2.1, v')
  have e3 := e1 x
  rw [hv] at e3
  refine e2.trans (Eq.trans ?_ e3.symm)
  rw [h.par_tauV hv, h.1]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => ?_) (Finset.sum_congr rfl fun e _ => ?_)) rfl
  · rw [h.ifOut hv z, h.ifaceH z]
  · rw [ndOut, ndOut, h.ndIn hv e]

end Congr

/-! ## 2. `κ` commutes with `τ`, with `(Id × ℛ)_*` and with `P` -/

section Comm

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {R : TargetProj L} {A : Anchors B}

variable (𝔅 A) in
/-- The anchors are off the discs at the punctures and the nodal points. -/
def AnchorsOffAll : Prop := ∀ i, ∀ y ∈ A.Υ i, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ 𝔅.disc x

theorem AnchorsOffAll.anchorsOff (hA : AnchorsOffAll 𝔅 A) (hB : B.IsBuilding 3 (δ.δ 0).δ) : AnchorsOff 𝔅 A := fun i p hp c y => by
  rw [← disc_eq (hB := hB) (𝔅 := 𝔅) y]
  exact hA i p hp _ (Or.inr (mem_nodalPts_sigma.2 y.2))

theorem anchorLevel_push (hA : AnchorsOffAll 𝔅 A) (v : (ZSp δ hB N) 0) : anchorLevel 𝔅 L hB A (pushV 𝔅 R hB v) = anchorLevel 𝔅 L hB A v := by
  funext i
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  rw [mapOf_pushV 𝔅 R hB v fun h => hA i p hp p (Or.inl h) (𝔅.mem_disc (Or.inl h))]

/-- **`ℓ ∘ P = ℓ`.** -/
theorem anchorLevel_tgt (hA : AnchorsOffAll 𝔅 A) (x : (GSp δ hB N) 0) : anchorLevel 𝔅 L hB A (tgt hβ 𝔅 R hB x).2.2 = anchorLevel 𝔅 L hB A x.2.2 := by
  have h1 := hA.anchorsOff hB
  exact (anchorLevel_tau hβ h1).trans ((anchorLevel_push hA _).trans (anchorLevel_tau hβ h1))

variable (K : Constraints (E := E) 𝔅 A L.emb R.toFun)

variable (L hB) in
/-- `κ` on the triples `(r, a, ũ)`. -/
def kapG (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := (x.1, x.2.1, K.kap L hB x.2.2)

variable {K}

theorem eqOnDiscs_kap {v : (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) : EqOnDiscs 𝔅 L hB v (K.kap L hB v) :=
  ⟨rfl, fun q _ hy => Constraints.mapOf_kap_off hv fun z hz h => Set.disjoint_left.1 (K.core z hz _ (pairPt_mem q)) h hy⟩

theorem kapG_mem_tauDom {x : (GSp δ hB N) 0} (hv : x.2.2 ∈ K.dom L hB) (hx : x ∈ tauDom hβ 𝔅 L hB) : kapG L hB K x ∈ tauDom hβ 𝔅 L hB :=
  ⟨(eqOnDiscs_kap hv).tauOpen rfl hx.1, hx.2⟩

/-- **`κ ∘ τ = τ ∘ κ`.** -/
theorem kap_tau (hA : AnchorsOffAll 𝔅 A) {x : (GSp δ hB N) 0} (hv : x.2.2 ∈ K.dom L hB) :
    tauV hβ 𝔅 L hB x ∈ K.dom L hB ∧ K.kap L hB (tauV hβ 𝔅 L hB x) = tauV hβ 𝔅 L hB (kapG L hB K x) := by
  have hD := eqOnDiscs_kap hv
  have hoff : ∀ z ∈ K.pts, ∀ y ∈ tsupport (K.χ z), ∀ q, y ∉ 𝔅.disc (pairPt (B := B) q) := fun z hz y hy q h =>
    Set.disjoint_left.1 (K.core z hz _ (pairPt_mem q)) hy h
  refine Constraints.kap_comm_of_eqOn (T := fun v => tauV hβ 𝔅 L hB ((x.1, x.2.1, v) : (GSp δ hB N) 0)) hv (Or.inl rfl) (fun i y hy => ?_)
    (fun z hz y hy => ⟨mapOf_tau_off (hoff z hz y hy), mapOf_tau_off (hoff z hz y hy)⟩) (fun y _ hy => ?_) (hD.par_tauV (x := x) rfl)
  · exact congrArg Prod.fst (mapOf_tau_off fun q => hA i y hy _ (pairPt_mem q))
  · have h1 := hD.mapOf_tauV (hβ := hβ) (x := x) rfl y
    rw [Constraints.mapOf_kap_off hv hy] at h1
    exact sub_left_injective h1

/-- **`κ ∘ (Id × ℛ)_* = (Id × ℛ)_* ∘ κ`.** -/
theorem kap_push (hA : AnchorsOffAll 𝔅 A) {v : (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) :
    pushV 𝔅 R hB v ∈ K.dom L hB ∧ K.kap L hB (pushV 𝔅 R hB v) = pushV 𝔅 R hB (K.kap L hB v) := by
  have hn : ∀ i, ∀ y ∈ A.Υ i, y ∉ B.punct := fun i y hy h => hA i y hy y (Or.inl h) (𝔅.mem_disc (Or.inl h))
  refine Constraints.kap_comm_of_eqOn (T := pushV 𝔅 R hB) hv (Or.inr rfl) (fun i y hy => ?_) (fun z hz y hy => ?_) (fun y hy hy' => ?_) ?_
  · rw [mapOf_pushV 𝔅 R hB v (hn i y hy)]
  · have h1 := K.notMem_punct hz hy
    exact ⟨mapOf_pushV 𝔅 R hB v h1, mapOf_pushV 𝔅 R hB _ h1⟩
  · rw [mapOf_pushV 𝔅 R hB _ hy, mapOf_pushV 𝔅 R hB _ hy, Constraints.mapOf_kap_off hv hy']
  · rw [par_pushV, par_pushV]; rfl

lemma tgt_eq_mk (x : (GSp δ hB N) 0) : tgt hβ 𝔅 R hB x = (x.1, x.2.1, tauV hβ 𝔅 L hB (pushG 𝔅 R hB (tau hβ 𝔅 L hB x))) := rfl

lemma kapG_push (hA : AnchorsOffAll 𝔅 A) {x : (GSp δ hB N) 0} (hv : x.2.2 ∈ K.dom L hB) :
    kapG L hB K (pushG 𝔅 R hB x) = pushG 𝔅 R hB (kapG L hB K x) := by
  have h1 := (kap_push hA hv).2
  rw [kapG, pushG, pushG, kapG]
  exact congrArg (fun w => ((x.1, x.2.1, w) : (GSp δ hB N) 0)) h1

lemma kapG_tau (hA : AnchorsOffAll 𝔅 A) {x : (GSp δ hB N) 0} (hv : x.2.2 ∈ K.dom L hB) :
    kapG L hB K (tau hβ 𝔅 L hB x) = tau hβ 𝔅 L hB (kapG L hB K x) := by
  have h1 := (kap_tau (hβ := hβ) hA hv).2
  rw [tau, tau]
  exact congrArg (fun w => ((x.1, x.2.1, w) : (GSp δ hB N) 0)) h1

/-- **`κ ∘ P = P ∘ κ`** (8.3), at every `(r, a, ũ)` with `ũ` in the domain of `κ`. -/
theorem kap_tgt (hA : AnchorsOffAll 𝔅 A) {x : (GSp δ hB N) 0} (hv : x.2.2 ∈ K.dom L hB) :
    (tgt hβ 𝔅 R hB x).2.2 ∈ K.dom L hB ∧ kapG L hB K (tgt hβ 𝔅 R hB x) = tgt hβ 𝔅 R hB (kapG L hB K x) := by
  have a1 := (kap_tau (hβ := hβ) hA hv).1
  have b1 : (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)).2.2 ∈ K.dom L hB := (kap_push hA a1).1
  refine ⟨(kap_tau (hβ := hβ) hA b1).1, ?_⟩
  rw [tgt, tgt, kapG_tau hA b1, kapG_push hA (x := tau hβ 𝔅 L hB x) a1, kapG_tau hA hv]

end Comm

end SFT
