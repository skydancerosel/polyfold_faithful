import SFT.Orbit.OrbitValues

/-!
# The retraction at an interface

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28 on the level of `[0,1) × Z_D`; blueprint for the buildings, 8.1.
The same statement at a node is `SFT/Building/NodeCoretraction.lean` (`nodRetraction`, `fnZ_nodRet`).

Let `ℛ : ℝᴺ → ℝᴺ` be smooth, a retraction of an open set `O ⊇ γ(S¹)` onto `S ⊆ O` (`S` is the image of a manifold `Q`), and
`τ = K ∘ ⊕̄` the retraction of `𝒰 = V ∩ ⊕̄⁻¹(W)`.

* **`ifRet = τ ∘ (Id × ℛ̃_*) ∘ τ`**, equal to `K ∘ ℛ̃_* ∘ ⊕̄` (`ifRet_eq`).
* **`ifDom`**: the `q ∈ 𝒰` for which `⊕̄(q)` has values in `ℝ × O`, and `ℛ̃_*(⊕̄(q)) ∈ W`.  It is open (`isOpen_ifDom`) and contains the
  `(0, u)` with `u` in `ℝ × O` (`zero_mem_ifDom`).  `mem_valSet_of_corK`: it is sufficient that the two maps of `τ(q)` have values in
  `ℝ × O`; this is the form of the condition used for several interfaces and nodes.
* **`ifRet_spec`**: `ifRet` maps `ifDom` to itself, `ifRet ∘ ifRet = ifRet`, `r` does not change, and `⊕̄(ifRet q) = ℛ̃_*(⊕̄(q))`;
  **`isScSmoothOn_ifRet`**; **`ifRet_eq_self_iff`**: the fixed points are the `q` with `τ(q) = q` and `⊕̄(q)` in `ℝ × S`.
* **`ifRet_fst`**, **`ifRet_snd`** (locality): on `s ≤ R/2 - 1`, resp. `-s' ≤ R/2 - 1`, the map `ifRet` is `u ↦ ℛ̃ ∘ u`.  So `ifRet` and
  the pointwise map `ℛ̃` on the rest of a curve fit together, and several interfaces and nodes can be treated at once.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (F : OrbitMap o o)

/-- **The retraction at an interface** `τ ∘ (Id × ℛ̃_*) ∘ τ`, with `τ = K ∘ ⊕̄`. -/
def ifRet (q : Ico (0 : ℝ) 1 × ZD D o) : Ico (0 : ℝ) 1 × ZD D o :=
  corK hβ hγ₀ A (glueBar hβ ((corK hβ hγ₀ A (glueBar hβ q)).1, F.mapZD D (corK hβ hγ₀ A (glueBar hβ q)).2))

/-- **The domain**: `q ∈ 𝒰`, `⊕̄(q)` has values in `ℝ × O`, and `ℛ̃_*(⊕̄(q)) ∈ W`. -/
def ifDom (O : Set (RN N)) : Set (Ico (0 : ℝ) 1 × ZD D o) :=
  {q | q ∈ uSet hβ hγ₀ A ∧ glueBar hβ q ∈ valSet hβ O ∧ F.mapYD D hβ (glueBar hβ q) ∈ wSet hβ hγ₀ A}

/-- `ifRet = K ∘ ℛ̃_* ∘ ⊕̄` on `𝒰`. -/
theorem ifRet_eq {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ uSet hβ hγ₀ A) :
    ifRet hβ hγ₀ A F q = corK hβ hγ₀ A (F.mapYD D hβ (glueBar hβ q)) := by
  rw [ifRet, F.mapYD_corK hβ hγ₀ A hq.2]

variable {O S : Set (RN N)}

/-- **The domain is open.** -/
theorem isOpen_ifDom (hO : IsOpen O) (h : range γ₀ ⊆ O) : IsOpen (ifDom (D := D) hβ hγ₀ A F O) := by
  have h1 : ContinuousOn (fun q : Ico (0 : ℝ) 1 × ZD D o => glueBar hβ q) (uSet hβ hγ₀ A) :=
    (isScSmoothOn_glueBar hβ).continuousOn.mono (uSet_subset hβ hγ₀ A)
  have h2 : Continuous (F.mapYD D hβ) := continuousOn_univ.1 (F.isScSmoothMap_mapYD hβ).continuousOn
  exact h1.isOpen_inter_preimage (isOpen_uSet hβ hγ₀ A)
    ((isOpen_valSet hβ hγ₀ hO h).inter ((isOpen_wSet hβ hγ₀ A).preimage h2))

/-- The domain contains the pairs `(0, u)` with values in `ℝ × O`. -/
theorem zero_mem_ifDom {r : Ico (0 : ℝ) 1} (hr : (r : ℝ) = 0) {u : ZD D o} (hu : tripleIn O u.1) :
    (r, u) ∈ ifDom hβ hγ₀ A F O := by
  refine ⟨zero_mem_uSet hβ hγ₀ A hr u, ?_, ?_⟩
  · rw [glueBar_node hβ (p := (r, u)) hr]; exact hu
  · rw [glueBar_node hβ (p := (r, u)) hr]; exact node_mem_wSet hβ hγ₀ A _

/-- **The condition in terms of `K`**: if the two maps of `K(y)` have values in `ℝ × O`, then so does `y`. -/
theorem mem_valSet_of_corK {y : YD D o hβ} (hy : y ∈ wSet hβ hγ₀ A) (h : tripleIn O (corK hβ hγ₀ A y).2.1) : y ∈ valSet hβ O := by
  induction y using YD.ind with
  | h0 u => exact h
  | h1 z =>
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := (mem_Z_iff_coord x₀ y₀ (XDot.abs_ne hβ z.2)).1 hp'
    rcases le_or_gt p.1.1 (expProfile (XDot.par hβ z.2).abs / 2 + 1) with h1 | h1
    · have h2 := corK_agree_fst hβ hγ₀ A x₀ y₀ hy p hp h1
      have h3 := h.1 (sigmaP x₀ p)
      rw [h2] at h3; exact h3
    · have h0 : -expProfile (XDot.par hβ z.2).abs ≤ (lowPt (expProfile (XDot.par hβ z.2).abs)
          (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) p hp).1.1 := by
        have : (0 : ℝ) ≤ p.1.1 := p.1.2
        change _ ≤ p.1.1 - _
        linarith
      have h2 := corK_agree_snd hβ hγ₀ A x₀ y₀ hy _ h0 (by
        change -(p.1.1 - expProfile (XDot.par hβ z.2).abs) ≤ _
        linarith)
      have h3 := h.2 (sigmaN y₀ (lowPt (expProfile (XDot.par hβ z.2).abs)
        (glTwist (GluePar.coord x₀ y₀ (XDot.par hβ z.2)) : S1) p hp))
      rw [h2, zPtN, upPt_lowPt hp h0] at h3
      exact h3

/-- A sufficient condition for `q ∈ ifDom`, in terms of `τ(q)`. -/
theorem mem_ifDom_of_corK {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ uSet hβ hγ₀ A) (h : tripleIn O (corK hβ hγ₀ A (glueBar hβ q)).2.1)
    (h' : F.mapYD D hβ (glueBar hβ q) ∈ wSet hβ hγ₀ A) : q ∈ ifDom hβ hγ₀ A F O :=
  ⟨hq, mem_valSet_of_corK hβ hγ₀ A hq.2 h, h'⟩

/-- `⊕̄(ifRet q) = ℛ̃_*(⊕̄ q)`. -/
theorem glueBar_ifRet {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ uSet hβ hγ₀ A) :
    glueBar hβ (ifRet hβ hγ₀ A F q) = F.mapYD D hβ (glueBar hβ q) := by
  rw [ifRet_eq hβ hγ₀ A F hq, glueBar_corK]

/-- `ifRet` does not change `r`. -/
theorem ifRet_r {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ uSet hβ hγ₀ A) : (ifRet hβ hγ₀ A F q).1 = q.1 := by
  rw [ifRet_eq hβ hγ₀ A F hq, rBar_corK, F.rBarY_mapYD, rBarY_glueBar]

/-- **The retraction at an interface is sc-smooth.** -/
theorem isScSmoothOn_ifRet (hO : IsOpen O) (h : range γ₀ ⊆ O) :
    (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (ifRet hβ hγ₀ A F) (ifDom hβ hγ₀ A F O) := by
  have ho := isOpen_ifDom (D := D) hβ hγ₀ A F hO h
  have h1 : (izPolyfold D o).IsScSmoothOn (yPolyfold D o hβ) (fun q => F.mapYD D hβ (glueBar hβ q)) (ifDom hβ hγ₀ A F O) :=
    IsScSmoothOn.comp (F.isScSmoothMap_mapYD hβ) ((isScSmoothOn_glueBar hβ).mono ho fun q hq => hq.1.1) (mapsTo_univ _ _)
  exact (IsScSmoothOn.comp (isScSmoothOn_corK hβ hγ₀ A) h1 fun q hq => hq.2.2).congr fun q hq => (ifRet_eq hβ hγ₀ A F hq.1).symm

/-- **`ifRet` is a retraction of its domain.** -/
theorem ifRet_spec (hS : S ⊆ O) (hm : MapsTo F.f O S) (hf : ∀ x ∈ S, F.f x = x) {q : Ico (0 : ℝ) 1 × ZD D o}
    (hq : q ∈ ifDom hβ hγ₀ A F O) : ifRet hβ hγ₀ A F q ∈ ifDom hβ hγ₀ A F O ∧
      ifRet hβ hγ₀ A F (ifRet hβ hγ₀ A F q) = ifRet hβ hγ₀ A F q ∧ glueBar hβ (ifRet hβ hγ₀ A F q) ∈ valSet hβ S := by
  have h1 := glueBar_ifRet hβ hγ₀ A F hq.1
  have h2 : F.mapYD D hβ (glueBar hβ q) ∈ valSet hβ S := mapYD_mem_valSet hβ F hm hq.2.1
  have h3 := mapYD_eq_self hβ F hf h2
  have h4 : ifRet hβ hγ₀ A F q ∈ uSet hβ hγ₀ A := by
    refine ⟨?_, by change glueBar hβ (ifRet hβ hγ₀ A F q) ∈ wSet hβ hγ₀ A; rw [h1]; exact hq.2.2⟩
    rw [ifRet_eq hβ hγ₀ A F hq.1]; exact corK_mem_vSet hβ hγ₀ A _
  refine ⟨⟨h4, ?_, ?_⟩, ?_, ?_⟩
  · rw [h1]; exact valSet_mono hβ hS h2
  · rw [h1, h3]; exact hq.2.2
  · rw [ifRet_eq hβ hγ₀ A F h4, h1, h3, ifRet_eq hβ hγ₀ A F hq.1]
  · rw [h1]; exact h2

/-- **The fixed points of `ifRet`**: `τ(q) = q`, and `⊕̄(q)` has values in `ℝ × S`. -/
theorem ifRet_eq_self_iff (hS : S ⊆ O) (hm : MapsTo F.f O S) (hf : ∀ x ∈ S, F.f x = x) {q : Ico (0 : ℝ) 1 × ZD D o}
    (hq : q ∈ ifDom hβ hγ₀ A F O) : ifRet hβ hγ₀ A F q = q ↔ corK hβ hγ₀ A (glueBar hβ q) = q ∧ glueBar hβ q ∈ valSet hβ S := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (ifRet_spec hβ hγ₀ A F hS hm hf hq).2.2
    rw [h] at h1
    have h2 := ifRet_eq hβ hγ₀ A F hq.1
    rw [mapYD_eq_self hβ F hf h1, h] at h2
    exact ⟨h2.symm, h1⟩
  · rw [ifRet_eq hβ hγ₀ A F hq.1, mapYD_eq_self hβ F hf h.2, h.1]

/-! ## Locality -/

section Local

variable (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

include hβ in
/-- The glued map is `ũ^x` for `s ≤ R/2 - 1`. -/
lemma gluedFun_zPt_of_le {q : Ico (0 : ℝ) 1 × ZD D o} {a : D.GluePar} (ha0 : a.abs ≠ 0) (ha : aBar q = a) (p : HalfP)
    (h : p.1.1 ≤ expProfile a.abs) (h' : p.1.1 ≤ expProfile a.abs / 2 - 1) :
    gluedFun β q (zPt x₀ y₀ a p h) = q.2.1.1 (sigmaP x₀ p) := by
  rw [gluedFun, ha, zPt, glueFun_twoPt β ha0, hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul,
    add_zero]

include hβ in
/-- The glued map is `φ(r) ∗ ũ^y` for `-s' ≤ R/2 - 1`. -/
lemma gluedFun_zPtN_of_le {q : Ico (0 : ℝ) 1 × ZD D o} {a : D.GluePar} (ha0 : a.abs ≠ 0) (ha : aBar q = a) (p : HalfN)
    (h : -expProfile a.abs ≤ p.1.1) (h' : -p.1.1 ≤ expProfile a.abs / 2 - 1) :
    gluedFun β q (zPtN x₀ y₀ a p h) = tShift (expProfile q.1) (q.2.1.2.2 (sigmaN y₀ p)) := by
  have e : ((upPt (expProfile a.abs) (glTwist (GluePar.coord x₀ y₀ a) : S1) p h).1 : ℝ) = p.1.1 + expProfile a.abs := rfl
  rw [gluedFun, ha, zPtN_eq, zPt, glueFun_twoPt β ha0, hβ.one_of_le (-_) (by rw [e]; linarith), hβ.zero_of_ge (by rw [e]; linarith),
    one_smul, zero_smul, zero_add, lowPt_upPt]

/-- **Locality, `x`-side**: `(ifRet q)^x = ℛ̃ ∘ ũ^x` for `s ≤ R/2 - 1`, `R = φ(|a(q)|)`; for `r = 0` everywhere. -/
theorem ifRet_fst {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ ifDom hβ hγ₀ A F O) (p : HalfP)
    (hp : (q.1 : ℝ) = 0 ∨ p.1.1 ≤ expProfile (aBar q).abs / 2 - 1) :
    (ifRet hβ hγ₀ A F q).2.1.1 (sigmaP x₀ p) = tmap F.f (q.2.1.1 (sigmaP x₀ p)) := by
  let y₀ : D.Y.Dec := Classical.arbitrary _
  rw [ifRet_eq hβ hγ₀ A F hq.1]
  have h3 := hq.2.2
  rcases q.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm]; rfl
  · have hp := hp.resolve_left h0.ne'
    have hv : q ∈ vPos D o := ⟨hq.1.1, h0⟩
    have ha : aBar q = XDot.par hβ (gluePos hβ q).2 := (par_gluedPt hβ hv).symm
    rw [ha] at hp
    have h1 := three_lt_abs (XDot.abs_ne hβ (gluePos hβ q).2)
    have hp' : p.1.1 ≤ expProfile (XDot.par hβ (gluePos hβ q).2).abs := by linarith
    rw [glueBar_glued hβ h0] at h3 ⊢
    refine (corK_agree_fst hβ hγ₀ A x₀ y₀ h3 p hp' (by change _ ≤ expProfile (XDot.par hβ (gluePos hβ q).2).abs / 2 + 1; linarith)).trans ?_
    refine (F.map_mapXDot hβ (gluePos hβ q).2 (OrbitMap.zPt_mem_Z x₀ y₀ (XDot.abs_ne hβ (gluePos hβ q).2) p hp')).trans ?_
    refine congrArg (tmap F.f) ((congrFun (map_gluedPt hβ hv) _).trans ?_)
    exact gluedFun_zPt_of_le hβ x₀ y₀ (XDot.abs_ne hβ (gluePos hβ q).2) ha p hp' hp

/-- **Locality, `y`-side**: `(ifRet q)^y = ℛ̃ ∘ ũ^y` for `-s' ≤ R/2 - 1`; for `r = 0` everywhere. -/
theorem ifRet_snd {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ ifDom hβ hγ₀ A F O) (p : HalfN)
    (hp : (q.1 : ℝ) = 0 ∨ -p.1.1 ≤ expProfile (aBar q).abs / 2 - 1) :
    (ifRet hβ hγ₀ A F q).2.1.2.2 (sigmaN y₀ p) = tmap F.f (q.2.1.2.2 (sigmaN y₀ p)) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  rw [ifRet_eq hβ hγ₀ A F hq.1]
  have h3 := hq.2.2
  rcases q.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm]; rfl
  · have hp := hp.resolve_left h0.ne'
    have hv : q ∈ vPos D o := ⟨hq.1.1, h0⟩
    have ha : aBar q = XDot.par hβ (gluePos hβ q).2 := (par_gluedPt hβ hv).symm
    have hr : ((gluePos hβ q).1 : ℝ) = q.1 := coe_posPart h0
    rw [ha] at hp
    have h1 := three_lt_abs (XDot.abs_ne hβ (gluePos hβ q).2)
    have hp' : -expProfile (XDot.par hβ (gluePos hβ q).2).abs ≤ p.1.1 := by linarith
    rw [glueBar_glued hβ h0] at h3 ⊢
    refine (corK_agree_snd hβ hγ₀ A x₀ y₀ h3 p hp' (by change _ ≤ expProfile (XDot.par hβ (gluePos hβ q).2).abs / 2 + 1; linarith)).trans ?_
    refine (congrArg (tShift _) ((F.map_mapXDot hβ (gluePos hβ q).2
      (OrbitMap.zPtN_mem_Z x₀ y₀ (XDot.abs_ne hβ (gluePos hβ q).2) p hp')).trans (congrArg (tmap F.f)
        ((congrFun (map_gluedPt hβ hv) _).trans
          (gluedFun_zPtN_of_le hβ x₀ y₀ (XDot.abs_ne hβ (gluePos hβ q).2) ha p hp' hp))))).trans ?_
    change tShift (-expProfile (gluePos hβ q).1) (tmap F.f (tShift (expProfile q.1) _)) = _
    rw [hr]
    refine Prod.ext ?_ rfl
    change _ + _ + _ = _
    simp only [tmap]
    ring

end Local

end SFT
