import SFT.Building.InterfaceTransitionLift
import SFT.Building.MapSpaceShift
import SFT.Building.NodeTransition

/-!
# The coordinates of a map at a nodal pair and at an interface pair

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 and 8.1; *Polyfold constructions for SFT*, Definition 3.3.

The maps `q_n + h` of `MapSpace.lean` are read in the polar coordinates of the discs of a nodal pair.

* `crdE`: the coordinates of `ℝ × ℝᴺ`; `WeightSequence.wt δ o`: the sequence of the weights `δ_m(o)`.
* `exists_pairRead`: the restriction of a map to the two ends at a pair, minus the values at the two points, is an sc-operator with values in `H^{3,δ}(D, ℝ × ℝᴺ)`.
* **`ifaceOrb`**: the weighted orbit in `ℝᴺ` at an interface pair.
* **`ifaceH`**, `isScSmooth_ifaceH`, **`mapOf_lower`**, **`mapOf_upper`**: at an interface pair with the parameters `(c^x, c^y, m, ϑ)` the map is
  `(T s + c^x, γ(k t + m)) + h^x(s, t)` and `(-T s + c^y, γ(-k t + m + kϑ)) + h^y(-s, -t)`, `s ≥ 0`, with `h` sc-smooth in the map.
* **`nodeH`**, `isScSmooth_nodeH`, **`mapOf_nodeX`**, **`mapOf_nodeY`**: at a nodal pair inside a floor the map is `b + h^x`, `b + h^y`, with the value `b` at the node.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Restriction to the ends at a pair -/

section PairRead

variable {N : ℕ}

variable (N) in
/-- The coordinates of `ℝ × ℝᴺ`. -/
def crdE : Tgt N ≃L[ℝ] (Option (Fin N) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i => crd i v
      invFun := ofCrd
      map_add' := fun v w => funext fun i => crd_add i v w
      map_smul' := fun c v => funext fun i => crd_smul' c i v
      left_inv := ofCrd_crd
      right_inv := fun a => funext fun i => crd_ofCrd a i }

lemma crdE_apply (v : Tgt N) (i : Option (Fin N)) : crdE N v i = crd i v := rfl

lemma ofCrd_crdE (v : Tgt N) : ofCrd (fun i => crdE N v i) = v := ofCrd_crd v

variable {X : NodedSurface} {W : EndSystem X} {φ ψ : OpenPartialHomeomorph X.S ℂ} {x y : X.S}

/-- **The restriction to the two ends at a pair**, minus the values at the two points. -/
theorem exists_pairRead (hφ : W.IsDisk φ x) (hψ : W.IsDisk ψ y) (hx : x ∈ W.pts) (hy : y ∈ W.pts) {w : ℕ → ℝ} (h0 : 0 ≤ w 0)
    (hw : StrictMono w) (hwx : ∀ m, w m ≤ W.w m x) (hwy : ∀ m, w m ≤ W.w m y) (hℓ : 2 ≤ 3) :
    ∃ T : ScOperator (W.sp (Tgt N) 3 hℓ) (orbitSc N w h0 hw), ∀ h, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      valP (T 0 h) (upP p) = W.ev (Tgt N) hℓ 0 (X.polar φ p) h - W.ev (Tgt N) hℓ 0 x h ∧
      valN (T 0 h) (dnP p) = W.ev (Tgt N) hℓ 0 (X.polar ψ p) h - W.ev (Tgt N) hℓ 0 y h := by
  obtain ⟨T₁, h₁⟩ := EndSystem.exists_resOp hφ isSide_pos (M := modP w h0 hw) two_le_three_add (crdE N) hℓ hx (fun m => le_rfl) hwx
  obtain ⟨T₂, h₂⟩ := EndSystem.exists_resOp hψ isSide_neg (M := modN w h0 hw) two_le_three_add (crdE N) hℓ hy (fun m => le_rfl) hwy
  refine ⟨(swapSc N w h0 hw).comp (pairOp T₁ T₂), fun h p hp => ⟨?_, ?_⟩⟩
  · have e : upP p = (⟨p.1, hp⟩, (p.2 : S¹)) := Prod.ext (clampP_of_nonneg hp) rfl
    refine Eq.trans ?_ (ofCrd_crdE _)
    refine congrArg ofCrd (funext fun i => ?_)
    rw [e]
    refine (h₁ 0 h i ⟨p.1, hp⟩ p.2).trans ?_
    simp only [one_mul]
  · have hp' : -p.1 ≤ 0 := neg_nonpos.2 hp
    have e : dnP p = (⟨-p.1, hp'⟩, ((-p.2 : ℝ) : S¹)) := Prod.ext (clampN_of_nonneg hp) rfl
    refine Eq.trans ?_ (ofCrd_crdE _)
    refine congrArg ofCrd (funext fun i => ?_)
    rw [e]
    refine (h₂ 0 h i ⟨-p.1, hp'⟩ (-p.2)).trans ?_
    simp only [neg_mul, one_mul, neg_neg]

end PairRead

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 2. The orbit at an interface pair -/

/-- The weights `δ_m(o)` of an orbit. -/
def WeightSequence.wt (δ : WeightSequence J) (o : OrbitsStar H) (m : ℕ) : ℝ := (δ.δ m).δ o

lemma WeightSequence.wt_pos (δ : WeightSequence J) (o : OrbitsStar H) : 0 < δ.wt o 0 := (δ.δ 0).pos o

lemma WeightSequence.wt_mono (δ : WeightSequence J) (o : OrbitsStar H) : StrictMono (δ.wt o) := δ.strictMono o

lemma WeightSequence.wt_lt (δ : WeightSequence J) (o : OrbitsStar H) (m : ℕ) : δ.wt o m < 2 * Real.pi := (δ.δ m).lt o

lemma perOf_pos (z : (NodedSurface.sigma Y).S) : 0 < perOf B z := by
  rw [perOf]
  cases B.orbit z with
  | none => exact one_pos
  | some P => exact P.1.T_pos

lemma one_le_covOf (z : (NodedSurface.sigma Y).S) : 1 ≤ covOf B z := by
  rw [covOf]
  cases B.orbit z with
  | none => exact le_rfl
  | some P => exact P.1.one_le

section Orb

variable (δ) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

include hB in
theorem BaseLoops.isLoopEmbedding {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct) : IsLoopEmbedding 𝓘(ℝ, RN N) (L.emb ∘ L.γ z) := by
  obtain ⟨P, γ, -, -, h1, -⟩ := L.exists_rep (z := z) fun h => (hB.orbit_none z).1 h hz
  rw [h1]
  refine ⟨L.smooth.comp γ.2.smooth, L.embedding.injective.comp γ.2.inj, fun t h => γ.2.immersion t ?_⟩
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, RN N) (L.emb ∘ fun t : ℝ => γ.1 (t : S¹)) t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb (γ.1 (t : S¹))).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) t) :=
    mfderiv_comp t (L.smooth.mdifferentiableAt (by simp)) (γ.2.smooth.mdifferentiableAt (by simp))
  have h3 := h2.symm.trans h
  exact ContinuousLinearMap.ext fun v => L.immersion _ ((congrArg (fun T : ℝ →L[ℝ] RN N => T v) h3).trans (map_zero _).symm)

/-- **The weighted orbit `([γ], T, k, δ)` in `ℝᴺ` at an interface pair.** -/
def ifaceOrb (z : IfacePair B) : WOrbitRN N where
  toEmbeddedOrbit := EmbeddedOrbit.mk' (L.isLoopEmbedding δ hB (Or.inl (Or.inr ⟨_, z.2⟩) : z.1.1 ∈ B.punct)) (perOf_pos (B := B) z.1.1) (one_le_covOf (B := B) z.1.1)
  δ := δ.wt (B.orbit z.1.1)
  δ_pos := δ.wt_pos _
  δ_mono := δ.wt_mono _

lemma ifaceOrb_T (z : IfacePair B) : (ifaceOrb δ L hB z).T = perOf B z.1.1 := rfl
lemma ifaceOrb_k (z : IfacePair B) : (ifaceOrb δ L hB z).k = covOf B z.1.1 := rfl
lemma ifaceOrb_δ (z : IfacePair B) : (ifaceOrb δ L hB z).δ = δ.wt (B.orbit z.1.1) := rfl

lemma mem_ifaceOrb (z : IfacePair B) : L.emb ∘ L.γ z.1.1 ∈ (ifaceOrb δ L hB z).cls := ⟨0, shiftLoop_zero _⟩

end Orb

/-! ## 3. The coordinates at an interface pair -/

section Iface

lemma stdVal_pos (T : ℝ) (k : ℕ) (g : S¹ → RN N) (c m : ℝ) (p : ℝ × ℝ) : stdVal 1 T k g c m p = stdEnd (loopR g) T k c m p := by
  simp [stdVal, stdEnd, loopR]

lemma stdVal_neg (T : ℝ) (k : ℕ) (g : S¹ → RN N) (c m : ℝ) (p : ℝ × ℝ) :
    stdVal (-1) T k g c m p = stdEnd (loopR g) (-T) (-(k : ℤ)) c m p := by
  simp [stdVal, stdEnd, loopR]

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The remainder at an interface pair is an sc-smooth function of the map. -/
theorem exists_ifaceH (z : IfacePair B) : ∃ h : (ZSp δ hB N) 0 → (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0,
    IsScSmooth (E := ZSp δ hB N) (F := WeightedOrbit.sc (ifaceOrb δ L hB z)) univ h ∧ ∀ v, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
        stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) ((ZSp.par v).1 z).1 ((ZSp.par v).1 z).2.2.1 p + valP (h v) (upP p) ∧
      mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
        stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) ((ZSp.par v).1 z).2.1
          (((ZSp.par v).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v).1 z).2.2.2) p + valN (h v) (dnP p) := by
  let _ := hB.fintypeFree
  have p1 : z.1.1 ∈ B.punct := Or.inl (Or.inr ⟨_, z.2⟩)
  have p2 : z.1.2 ∈ B.punct := Or.inr (Or.inr ⟨_, z.2⟩)
  have m1 := (mem_pts_iff hB).2 (Or.inl p1)
  have m2 := (mem_pts_iff hB).2 (Or.inl p2)
  have eo := hB.orbit_iface _ _ z.2
  have eT : perOf B z.1.2 = perOf B z.1.1 := by rw [perOf, perOf, eo]
  have ek : covOf B z.1.2 = covOf B z.1.1 := by rw [covOf, covOf, eo]
  have eγ : L.γ z.1.2 = L.γ z.1.1 := (L.iface _ _ z.2).symm
  set o := ifaceOrb δ L hB z with ho
  obtain ⟨T, hT⟩ := exists_pairRead (N := N) (𝔅.isDisk hB m1) (𝔅.isDisk hB m2) m1 m2 (w := o.δ) o.δ_pos.le o.δ_mono (fun m => le_rfl)
    (fun m => (congrArg (δ.δ m).δ eo).le) (by norm_num)
  -- the part from the cut-off of the standard maps
  have hg : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ z.1.1)) := L.contDiff hB p1
  have hβ : ContDiff ℝ ∞ β₀ := Real.smoothTransition.contDiff
  set g := loopR (L.emb ∘ L.γ z.1.1) with hgd
  have hgp : ∀ t, g (t + 1) = g t := loopR_per _
  set T₀ := perOf B z.1.1
  set k₀ := covOf B z.1.1
  have std : ∀ (τ : ℝ) (κ : ℤ) {c m : NPar B × ℝ × ℝ → ℝ} {s : NPar B × ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ m → ContDiff ℝ ∞ s →
      ContDiff ℝ ∞ fun q => stdEnd g τ κ (c q) (m q) (s q) := fun τ κ c m s hc hm hs =>
    ((contDiff_const.mul (contDiff_fst.comp hs)).add hc).prodMk (hg.comp ((contDiff_const.mul (contDiff_snd.comp hs)).add hm))
  have hn : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℝ => q.1.1 z := (contDiff_apply _ _ z).comp (contDiff_fst.comp contDiff_fst)
  have per : ∀ (τ : ℝ) (κ : ℤ) (c m s t : ℝ), stdEnd g τ κ c m (s, t + 1) = stdEnd g τ κ c m (s, t) := fun τ κ c m s t => Prod.ext rfl (by
    simp only [stdEnd]
    rw [show (κ : ℝ) * (t + 1) + m = κ * t + m + ((κ : ℤ) : ℝ) by ring, periodic_int hgp])
  obtain ⟨G, hG, hGv⟩ := exists_orbitFamily (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono) (P := NPar B) (O := univ) isOpen_univ
    (f := fun q => (β₀ q.2.1 - 1) • stdEnd g T₀ k₀ (q.1.1 z).1 (q.1.1 z).2.2.1 q.2)
    (g := fun q => (β₀ (-q.2.1) - 1) • stdEnd g (-T₀) (-(k₀ : ℤ)) (q.1.1 z).2.1 ((q.1.1 z).2.2.1 + k₀ * (q.1.1 z).2.2.2) (-q.2.1, -q.2.2))
    (((hβ.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const).smul (std _ _ (contDiff_fst.comp hn)
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hn))) contDiff_snd)).contDiffOn
    (((hβ.comp (contDiff_fst.comp contDiff_snd).neg).sub contDiff_const).smul (std _ _ (contDiff_fst.comp (contDiff_snd.comp hn))
      ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hn))).add
        (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp hn)))))
      ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd).neg))).contDiffOn
    (fun p _ s t => by simp only [per])
    (fun p _ s t => by
      have := per (-T₀) (-(k₀ : ℤ)) (p.1 z).2.1 ((p.1 z).2.2.1 + k₀ * (p.1 z).2.2.2) (-s) (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      simp only [this]) (S := 1)
    (fun p _ s hs t => by simp only [Real.smoothTransition.one_of_one_le hs, sub_self, zero_smul])
    (fun p _ s hs t => by simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ -s by linarith), sub_self, zero_smul])
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  have hres : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) univ fun v => ZSp.rest v :=
    (sndSc _ _).isScSmooth hu
  have hz : ∀ {x} (_ : x ∈ B.punct) (v : (ZSp δ hB N) 0), (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest v) = 0 :=
    fun hx v => (EndSystem.ev_mem (ZSp.rest v)).2.1 _ hx
  refine ⟨fun v => T 0 (ZSp.rest v) + G (ZSp.par v), (IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hres (mapsTo_univ _ _)).add hu
    (IsScSmooth.comp hu (isScDomain_univ _) hG hpar (mapsTo_univ _ _)), fun v p hp => ⟨?_, ?_⟩⟩
  · have s1 : stdMap 𝔅 L (ZSp.par v) ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
        β₀ p.1 • stdEnd g T₀ k₀ ((ZSp.par v).1 z).1 ((ZSp.par v).1 z).2.2.1 p := by
      rw [hgd, ← stdVal_pos]; exact stdMap_polar hB (ZSp.par v) (.inl z) hp
    rw [valP_add, (hT _ p hp).1, hz p1, sub_zero, mapOf_eq, s1]
    have h2 := (hGv (ZSp.par v) (mem_univ _)).1 ⟨p.1, hp⟩ p.2
    rw [show upP p = (⟨p.1, hp⟩, (p.2 : S¹)) from Prod.ext (clampP_of_nonneg hp) rfl, h2]
    simp only [sub_smul, one_smul]
    abel
  · have hp' : -p.1 ≤ 0 := neg_nonpos.2 hp
    have s1 : stdMap 𝔅 L (ZSp.par v) ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
        β₀ p.1 • stdEnd g (-T₀) (-(k₀ : ℤ)) ((ZSp.par v).1 z).2.1 (((ZSp.par v).1 z).2.2.1 + k₀ * ((ZSp.par v).1 z).2.2.2) p := by
      rw [hgd, ← stdVal_neg]
      refine (stdMap_polar hB (ZSp.par v) (.inr (.inl z)) hp).trans ?_
      change β₀ p.1 • stdVal (-1) (perOf B z.1.2) (covOf B z.1.2) (L.emb ∘ L.γ z.1.2) ((ZSp.par v).1 z).2.1
        (((ZSp.par v).1 z).2.2.1 + k₀ * ((ZSp.par v).1 z).2.2.2) p = _
      rw [eT, ek, eγ]
    rw [valN_add, (hT _ p hp).2, hz p2, sub_zero, mapOf_eq, s1]
    have h2 := (hGv (ZSp.par v) (mem_univ _)).2 ⟨-p.1, hp'⟩ (-p.2)
    rw [show dnP p = (⟨-p.1, hp'⟩, ((-p.2 : ℝ) : S¹)) from Prod.ext (clampN_of_nonneg hp) rfl, h2]
    simp only [neg_neg, sub_smul, one_smul]
    abel

/-- **The remainder `h` at an interface pair.** -/
def ifaceH (z : IfacePair B) (v : (ZSp δ hB N) 0) : (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0 := (exists_ifaceH 𝔅 L hB z).choose v

theorem isScSmooth_ifaceH (z : IfacePair B) :
    IsScSmooth (E := ZSp δ hB N) (F := WeightedOrbit.sc (ifaceOrb δ L hB z)) univ (ifaceH 𝔅 L hB z) := (exists_ifaceH 𝔅 L hB z).choose_spec.1

variable {hB}

/-- **The map at the lower end of an interface pair**: `(T s + c^x, γ(k t + m)) + h^x(s, t)`. -/
theorem mapOf_lower (z : IfacePair B) (v : (ZSp δ hB N) 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
      stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) ((ZSp.par v).1 z).1 ((ZSp.par v).1 z).2.2.1 p +
        valP (ifaceH 𝔅 L hB z v) (upP p) := ((exists_ifaceH 𝔅 L hB z).choose_spec.2 v p hp).1

/-- **The map at the upper end of an interface pair**, in the coordinates `(-s', -t')`: `(-T s + c^y, γ(-k t + m + kϑ)) + h^y(-s, -t)`. -/
theorem mapOf_upper (z : IfacePair B) (v : (ZSp δ hB N) 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
      stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) ((ZSp.par v).1 z).2.1
          (((ZSp.par v).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v).1 z).2.2.2) p +
        valN (ifaceH 𝔅 L hB z v) (dnP p) := ((exists_ifaceH 𝔅 L hB z).choose_spec.2 v p hp).2

end Iface

/-! ## 4. The coordinates at a nodal pair inside a floor -/

section Node

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The remainder at a nodal pair which is not a pair of punctures is an sc-smooth function of the map. -/
theorem exists_nodeH {x y : (NodedSurface.sigma Y).S} (hxy : s(x, y) ∈ (NodedSurface.sigma Y).nodes) (hx : x ∉ B.punct) :
    ∃ h : (ZSp δ hB N) 0 → (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0,
      IsScSmooth (E := ZSp δ hB N) (F := orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) univ h ∧ ∀ v, mapOf δ 𝔅 L hB v y = mapOf δ 𝔅 L hB v x ∧
        ∀ p : ℝ × ℝ, 0 ≤ p.1 →
          mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart x) p) = nodeX (mapOf δ 𝔅 L hB v x) (h v) p ∧
          mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart y) p) = nodeY (mapOf δ 𝔅 L hB v x) (h v) p := by
  have hy := (notMem_punct_of_node hB hxy hx).1
  have nx : x ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, hxy, Sym2.mem_mk_left _ _⟩
  have ny : y ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, hxy, Sym2.mem_mk_right _ _⟩
  have m1 := (mem_pts_iff hB).2 (Or.inr nx)
  have m2 := (mem_pts_iff hB).2 (Or.inr ny)
  have ox := (hB.orbit_none x).2 hx
  have oy := (hB.orbit_none y).2 hy
  obtain ⟨T, hT⟩ := exists_pairRead (N := N) (𝔅.isDisk hB m1) (𝔅.isDisk hB m2) m1 m2 (w := δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)
    (fun m => (congrArg (δ.δ m).δ ox.symm).le) (fun m => (congrArg (δ.δ m).δ oy.symm).le) (by norm_num)
  have hu := isScDomain_univ (ZSp δ hB N)
  have hres : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) univ fun v => ZSp.rest v :=
    (sndSc _ _).isScSmooth hu
  -- the standard part vanishes on the discs at the pair
  have std : ∀ {u} (_ : u ∉ B.punct) (_ : u ∈ (NodedSurface.sigma Y).nodalPts) (v : (ZSp δ hB N) 0) {q}, q ∈ (𝔅.chart u).symm '' closedBall 0 1 →
      mapOf δ 𝔅 L hB v q = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (ZSp.rest v) := fun {u} hu hu' v {q} hq => by
    rw [mapOf_eq, stdMap_of_notMem, add_zero]
    exact fun z hz h => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl hz) (Or.inr hu') fun h => hu (h ▸ hz)) h hq
  have ball : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → expPolar p ∈ closedBall (0 : ℂ) 1 := fun hp => mem_closedBall_zero_iff.2 (by
    rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  have hD : s(x, y) ∈ (endSystem δ hB).D := ⟨hxy, fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption⟩
  have e : ∀ v : (ZSp δ hB N) 0, mapOf δ 𝔅 L hB v y = mapOf δ 𝔅 L hB v x := fun v => by
    rw [std hx nx v (𝔅.mem_disc (Or.inr nx)), std hy ny v (𝔅.mem_disc (Or.inr ny))]
    exact ((EndSystem.ev_mem (ZSp.rest v)).2.2.1 x y hD).symm
  refine ⟨fun v => T 0 (ZSp.rest v), IsScSmooth.comp hu (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hres (mapsTo_univ _ _),
    fun v => ⟨e v, fun p hp => ⟨?_, ?_⟩⟩⟩
  · rw [nodeX, (hT _ p hp).1, std hx nx v (q := (NodedSurface.sigma Y).polar (𝔅.chart x) p) ⟨_, ball hp, rfl⟩, std hx nx v (𝔅.mem_disc (Or.inr nx))]
    exact (add_sub_cancel _ _).symm
  · rw [nodeY, (hT _ p hp).2, ← e v, std hy ny v (q := (NodedSurface.sigma Y).polar (𝔅.chart y) p) ⟨_, ball hp, rfl⟩, std hy ny v (𝔅.mem_disc (Or.inr ny))]
    exact (add_sub_cancel _ _).symm

variable {x y : (NodedSurface.sigma Y).S} (hxy : s(x, y) ∈ (NodedSurface.sigma Y).nodes) (hx : x ∉ B.punct)

/-- **The remainder `h` at a nodal pair inside a floor.** -/
def nodeH (v : (ZSp δ hB N) 0) : (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0 := (exists_nodeH 𝔅 L hB hxy hx).choose v

theorem isScSmooth_nodeH : IsScSmooth (E := ZSp δ hB N) (F := orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) univ (nodeH 𝔅 L hB hxy hx) :=
  (exists_nodeH 𝔅 L hB hxy hx).choose_spec.1

variable {hB} (v : (ZSp δ hB N) 0)

include hxy hx in
theorem mapOf_node : mapOf δ 𝔅 L hB v y = mapOf δ 𝔅 L hB v x := ((exists_nodeH 𝔅 L hB hxy hx).choose_spec.2 v).1

/-- **The map on the disc of `x`** is `b + h^x`, with the value `b` at the node. -/
theorem mapOf_nodeX {p : ℝ × ℝ} (hp : 0 ≤ p.1) : mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart x) p) =
    nodeX (mapOf δ 𝔅 L hB v x) (nodeH 𝔅 L hB hxy hx v) p := (((exists_nodeH 𝔅 L hB hxy hx).choose_spec.2 v).2 p hp).1

/-- **The map on the disc of `y`** is `b + h^y`, with the value `b` at the node. -/
theorem mapOf_nodeY {p : ℝ × ℝ} (hp : 0 ≤ p.1) : mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart y) p) =
    nodeY (mapOf δ 𝔅 L hB v x) (nodeH 𝔅 L hB hxy hx v) p := (((exists_nodeH 𝔅 L hB hxy hx).choose_spec.2 v).2 p hp).2

end Node

end SFT
