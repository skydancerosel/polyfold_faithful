import SFT.Filler.LinearCoretraction

/-!
# The coretraction with the linear phase condition on `[0,1) × Z_D`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.53 and Lemmas 3.54, 3.55: the map of `SFT.Filler.LinearCoretraction` does not depend on the
coordinates, so it defines a map on the open neighbourhood `coreZSmall` of `{0} × Z_D` in `[0,1) × Z_D`.

* **`linZD r u`**; **`linZD_zdLift`**: in all coordinates it is `linMap`; `linZD_zero`: it is the identity for `r = 0`.
* `aBar_linZD`, `gluedFun_linZD`, **`glueBar_linZD`**: it changes neither the gluing parameter nor the glued map;
  **`linZD_eq_of_glueBar_eq`**: it depends only on `⊕̄(r, u)`; **`isScSmoothOn_linZD`**.
* **`linCore`**: the set of the `(r, u)` with `π_{(r, p)} h = h` in the coordinates `(p, h)` of `u`; `mem_linCore_iff`: this does not depend on the
  coordinates; **`linZD_mem_linCore`**, **`linZD_eq_self_iff`**: `linCore` is the set of fixed points.
* **`linZD_coreZD`**, **`coreZD_linZD`**: the comparison with the coretraction `coreZD` given by an averaging coordinate: each of the two maps is
  determined by the other one near `r = 0`.
* `nonempty_linData`: the choices exist for every weighted periodic orbit in `ℝᴺ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (B : PhaseNorm (orbitLoop hγ₀)) (hk : (o.k : ℤ) ≠ 0) {ε : ℝ} (hε : PhaseRadius (contDiff_orbitLoop hγ₀) B o.k ε)

/-- `linMap` for the orbit `o`. -/
def linO : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 → (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 :=
  linMap hβ (contDiff_orbitLoop hγ₀) B hk o.T

/-- `π_{(r, p)}` for the orbit `o`. -/
def projO (v : ℝ × Par4) (h : (WeightedOrbit.sc o) 0) : (WeightedOrbit.sc o) 0 :=
  linProj (h0 := o.δ_pos.le) (hmono := o.δ_mono) hβ (contDiff_orbitLoop hγ₀) B hk o.T v h

/-- **The coretraction on `Z_D`**: `K_lin ⊕̄ (r, u) = (r, linZD r u)`. -/
def linZD (r : ℝ) (u : ZD D o) : ZD D o :=
  zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
    ((linO hγ₀ hβ B hk ((r, (someParam D hγ₀ u).1), (someParam D hγ₀ u).2)).1.2,
      (linO hγ₀ hβ B hk ((r, (someParam D hγ₀ u).1), (someParam D hγ₀ u).2)).2)

include hε in
/-- **The map is given by `linMap` in all coordinates.** -/
theorem linZD_zdLift (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {r : ℝ} (hr : 0 ≤ r) {p : Par4} {w : (WeightedOrbit.sc o) 0}
    (hx : ((r, p), w) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε) : linZD hγ₀ hβ B hk r (zdLift hγ₀ x₀ y₀ (p, w)) =
      zdLift hγ₀ x₀ y₀ ((linO hγ₀ hβ B hk ((r, p), w)).1.2, (linO hγ₀ hβ B hk ((r, p), w)).2) := by
  set s := someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w)) with hs
  have h1 : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (s.1, s.2) = zdLift hγ₀ x₀ y₀ (p, w) :=
    zdLift_someParam hγ₀ _
  obtain ⟨h2, h3⟩ := (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).1 h1
  have h4 := linMap_rotate hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos hr h2 hx
  rw [← h3] at h4
  exact (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).2 h4

include hε in
/-- **At `r = 0` the map is the identity.** -/
theorem linZD_zero (u : ZD D o) : linZD hγ₀ hβ B hk 0 u = u := by
  have e := linMap_of_zero (h0 := o.δ_pos.le) (hmono := o.δ_mono) (T := o.T) hβ (contDiff_orbitLoop hγ₀) hk hε
    (someParam D hγ₀ u).1 (someParam D hγ₀ u).2
  rw [linZD, linO, e]
  exact zdLift_someParam hγ₀ u

include hβ in
lemma coreZSmall_subset : coreZSmall D hγ₀ ε ⊆ vSet D o := fun q hq => by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  exact (mem_vSet_zdLift_iff hγ₀ _ _ r p w).2 ((mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq).1

include hβ hε in
/-- `coreZSmall` contains `{0} × Z_D`. -/
lemma zero_mem_coreZSmall {r : Ico (0 : ℝ) 1} (hr : (r : ℝ) = 0) (u : ZD D o) : (r, u) ∈ coreZSmall D hγ₀ ε := by
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  refine (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).2 ?_
  rw [hr]; exact zero_mem_coreSmall' (contDiff_orbitLoop hγ₀) hε o.T_pos p w

/-! ## 1. The gluing parameter and the glued map -/

include hε in
/-- The image lies in `V`. -/
theorem linZD_mem_vSet {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) : (q.1, linZD hγ₀ hβ B hk q.1 q.2) ∈ vSet D o := by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
  rw [linZD_zdLift hγ₀ hβ B hk hε _ _ r.2.1 hs, mem_vSet_zdLift_iff]
  exact linMap_mem_coreDom (x := (((r : ℝ), p), w)) hβ (contDiff_orbitLoop hγ₀) hk hs.1

include hε in
/-- **The map does not change the gluing parameter.** -/
theorem aBar_linZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) : aBar (q.1, linZD hγ₀ hβ B hk q.1 q.2) = aBar q := by
  have h' := linZD_mem_vSet hγ₀ hβ B hk hε hq
  have hV := coreZSmall_subset hγ₀ hβ hq
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
  have e := linZD_zdLift hγ₀ hβ B hk hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) r.2.1 hs
  have hC : zdC (linZD hγ₀ hβ B hk r (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p, w))) =
      zdC (zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) (p, w)) := by
    rw [e, zdC_zdLift, zdC_zdLift]
    exact add_sub_add_right_eq_sub _ _ _
  rw [aBar_of_mem h', aBar_of_mem hV]
  refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr ?_⟩
  · exact congrArg (orbitRho o.T r) hC
  · simp only; rw [e]; rfl

include hε in
/-- **The glued map does not change** (Notes II, Lemma 3.54, for the linear condition). -/
theorem gluedFun_linZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) (h0 : 0 < (q.1 : ℝ)) :
    gluedFun β (q.1, linZD hγ₀ hβ B hk q.1 q.2) = gluedFun β q := by
  have h1 := aBar_linZD hγ₀ hβ B hk hε hq
  have h2 := linZD_mem_vSet hγ₀ hβ B hk hε hq
  have hV := coreZSmall_subset hγ₀ hβ hq
  obtain ⟨r, u⟩ := q
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
  have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
  have e := linZD_zdLift hγ₀ hβ B hk hε x₀ y₀ r.2.1 hs
  simp only at h1 h2 ⊢
  rw [e] at h1 h2 ⊢
  refine ext_twoPt (abs_aBar_ne ⟨hV, h0⟩) (fun z hz => gluedFun_of_notMem _ (by rwa [h1])) (fun z hz => gluedFun_of_notMem _ hz) x₀ y₀
    fun z hz => ?_
  have hα := coord_aBar_coreGl hγ₀ hV
  have hz' : z.1.1 ≤ glLength (coreGl o.T ((r : ℝ), p)) := by rw [← hα, glLength_coord]; exact hz
  rw [gluedFun_eq_gluedMap hγ₀ ⟨h2, h0⟩ h1 hα z hz hz', gluedFun_eq_gluedMap hγ₀ ⟨hV, h0⟩ rfl hα z hz hz']
  exact gluedMap_linMap hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos h0 hs z _

include hε in
/-- **`⊕̄ (r, linZD r u) = ⊕̄ (r, u)`.** -/
theorem glueBar_linZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) :
    glueBar hβ (q.1, linZD hγ₀ hβ B hk q.1 q.2) = glueBar hβ q := by
  rcases q.1.2.1.eq_or_lt with h | h
  · refine (glueBar_node hβ (p := (q.1, linZD hγ₀ hβ B hk q.1 q.2)) h.symm).trans
      ((congrArg (YD.node hβ) ?_).trans (glueBar_node hβ (p := q) h.symm).symm)
    change linZD hγ₀ hβ B hk q.1 q.2 = q.2
    rw [← h, linZD_zero hγ₀ hβ B hk hε]
  · have h2 := linZD_mem_vSet hγ₀ hβ B hk hε hq
    have hV := coreZSmall_subset hγ₀ hβ hq
    have e : gluedPt hβ (q.1, linZD hγ₀ hβ B hk q.1 q.2) = gluedPt hβ q := by
      refine XDot.ext' hβ ?_ ?_
      · exact (par_gluedPt hβ ⟨h2, h⟩).trans ((aBar_linZD hγ₀ hβ B hk hε hq).trans (par_gluedPt hβ ⟨hV, h⟩).symm)
      · exact (map_gluedPt hβ ⟨h2, h⟩).trans ((gluedFun_linZD hγ₀ hβ B hk hε hq h).trans (map_gluedPt hβ ⟨hV, h⟩).symm)
    have e' : gluePos hβ (q.1, linZD hγ₀ hβ B hk q.1 q.2) = gluePos hβ q := Prod.ext rfl e
    exact (glueBar_glued hβ (p := (q.1, linZD hγ₀ hβ B hk q.1 q.2)) h).trans
      ((congrArg (YD.glued hβ) e').trans (glueBar_glued hβ (p := q) h).symm)

include hε in
/-- **The map depends only on the glued element**: if `⊕̄ q = ⊕̄ q'` for `q, q'` in `coreZSmall`, then the images agree. -/
theorem linZD_eq_of_glueBar_eq {q q' : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) (hq' : q' ∈ coreZSmall D hγ₀ ε)
    (e : glueBar hβ q = glueBar hβ q') : linZD hγ₀ hβ B hk q.1 q.2 = linZD hγ₀ hβ B hk q'.1 q'.2 := by
  have er : q.1 = q'.1 := by rw [← rBarY_glueBar hβ q, e, rBarY_glueBar]
  obtain ⟨r, u⟩ := q
  obtain ⟨r', u'⟩ := q'
  obtain rfl : r = r' := er
  rcases r.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm, glueBar_node hβ h.symm] at e
    have e1 : u = u' := YD.node_injective hβ e
    rw [e1]
  set x₀ := Classical.arbitrary D.X.Dec
  set y₀ := Classical.arbitrary D.Y.Dec
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
  obtain ⟨⟨p', w'⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u'
  have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
  have hs' := (mem_coreZSmall_iff hγ₀ hβ _ _ r p' w').1 hq'
  have hV := (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r p w).2 hs.1
  have hV' := (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r p' w').2 hs'.1
  have ea : aBar (r, zdLift hγ₀ x₀ y₀ (p', w')) = aBar (r, zdLift hγ₀ x₀ y₀ (p, w)) := by
    rw [← aBarY_glueBar hβ hV, ← aBarY_glueBar hβ hV', e]
  have ef : gluedFun β (r, zdLift hγ₀ x₀ y₀ (p, w)) = gluedFun β (r, zdLift hγ₀ x₀ y₀ (p', w')) := by
    rw [glueBar_glued hβ h, glueBar_glued hβ h] at e
    have e2 := congrArg (fun z : XD D o hβ => XDot.map hβ z.2) (YD.glued_injective hβ e)
    exact (map_gluedPt hβ ⟨hV, h⟩).symm.trans (e2.trans (map_gluedPt hβ ⟨hV', h⟩))
  have hα := coord_aBar_coreGl hγ₀ hV
  have hα' : coreGl o.T ((r : ℝ), p') = coreGl o.T ((r : ℝ), p) := by
    rw [← hα, ← ea]; exact (coord_aBar_coreGl hγ₀ hV').symm
  have := linMap_congr_glued hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos h hs hs' hα' fun z hz => by
    have hz' : z.1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (p, w))).abs := by rw [← glLength_coord x₀ y₀, hα]; exact hz
    rw [← gluedFun_eq_gluedMap hγ₀ ⟨hV, h⟩ rfl hα z hz' hz, ← gluedFun_eq_gluedMap hγ₀ ⟨hV', h⟩ ea hα z hz' hz, ef]
  rw [linZD_zdLift hγ₀ hβ B hk hε x₀ y₀ r.2.1 hs, linZD_zdLift hγ₀ hβ B hk hε x₀ y₀ r.2.1 hs']
  have h3 := (zdLift_eq_iff hγ₀ x₀ x₀ y₀ y₀ _ _ _ _).2 (by
    simp only [vsub_self, neg_zero]
    exact ⟨this.1, this.2.trans (rotSc_zero_apply _).symm⟩)
  exact h3.symm

/-! ## 2. Sc-smoothness -/

include hε in
/-- **The map is sc-smooth on `coreZSmall`**, the points with `r = 0` included. -/
theorem isScSmoothOn_linZD : (icoPolyfold.prod (zdPolyfold D o)).IsScSmoothOn (zdPolyfold D o)
    (fun q => linZD hγ₀ hβ B hk q.1 q.2) (coreZSmall D hγ₀ ε) := by
  have hO := isOpen_coreZSmall (D := D) (ε := ε) hγ₀ hβ
  refine IsScSmoothOn.of_locally hO fun q₀ hq₀ => ?_
  obtain ⟨U, f, h0, hU, hf, h⟩ := exists_coreSection hγ₀ q₀
  have hV := hO.inter hU
  have key : ∀ q ∈ U, q ∈ coreZSmall D hγ₀ ε ↔ f q ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε := fun q hq => by
    obtain ⟨e1, e2⟩ := h q hq
    have e3 := mem_coreZSmall_iff (ε := ε) hγ₀ hβ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) q.1 (f q).1.2 (f q).2
    rw [e2, ← e1] at e3
    exact e3
  refine ⟨_, hV, ⟨hq₀, h0⟩, inter_subset_left, ?_⟩
  have g1 := isScSmoothOn_sc (isOpen_coreSmall o.T ε) (isScSmooth_linMap (N := N) (h0 := o.δ_pos.le) (hmono := o.δ_mono) (T := o.T) hβ
    (contDiff_orbitLoop hγ₀) hk hε o.δ_pos)
  have g2 := IsScSmoothOn.comp g1 (hf.mono hV inter_subset_right) fun q hq => (key q hq.2).1 hq.1
  let π : ScOperator (ScBanach.const (ℝ × Par4)) (ScBanach.const Par4) :=
    ⟨fun _ => ContinuousLinearMap.snd ℝ ℝ Par4, fun _ _ => rfl⟩
  have g3 := IsScSmoothOn.comp (isScSmoothMap_op (pairOp (π.comp (fstSc (ScBanach.const (ℝ × Par4)) (WeightedOrbit.sc o)))
    (sndSc _ _))) g2 (mapsTo_univ _ _)
  have g4 := IsScSmoothOn.comp (isScSmoothMap_zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)) g3
    (mapsTo_univ _ _)
  refine g4.congr fun q hq => ?_
  obtain ⟨e1, e2⟩ := h q hq.2
  have e3 := (key q hq.2).1 hq.1
  have e4 : 0 ≤ (f q).1.1 := by rw [e1]; exact q.1.2.1
  have e5 := linZD_zdLift hγ₀ hβ B hk hε (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) e4 (p := (f q).1.2) (w := (f q).2) e3
  rw [e1, e2] at e5
  refine Eq.trans ?_ e5.symm
  rw [← e1]; rfl

/-! ## 3. The splicing core -/

variable (D) in
/-- **The splicing core** in `[0,1) × Z_D`: `(r, u) ∈ V` and `π_{(r, p)} h = h` for the coordinates `(p, h)` of `u`. -/
def linCore : Set (Ico (0 : ℝ) 1 × ZD D o) :=
  {q | ((q.1 : ℝ), (someParam D hγ₀ q.2).1) ∈ corePar o.T ∧
    projO hγ₀ hβ B hk ((q.1 : ℝ), (someParam D hγ₀ q.2).1) (someParam D hγ₀ q.2).2 = (someParam D hγ₀ q.2).2}

/-- The condition `π_{(r, p)} h = h` is invariant under rotations. -/
lemma proj_rotate {r : ℝ} (hr : 0 ≤ r) {θ θ' : S1} {p p' : Par4} (hp : RotPar (o.k : ℤ) θ θ' p p') {h : (WeightedOrbit.sc o) 0}
    (h1 : (r, p) ∈ corePar o.T) (h2 : projO hγ₀ hβ B hk (r, p) h = h) : (r, p') ∈ corePar o.T ∧
      projO hγ₀ hβ B hk (r, p') (rotSc N o.δ o.δ_pos.le o.δ_mono θ (-θ') 0 h) = rotSc N o.δ o.δ_pos.le o.δ_mono θ (-θ') 0 h := by
  rcases hr.eq_or_lt with h3 | h3
  · obtain rfl : (0 : ℝ) = r := h3
    exact ⟨mem_corePar_of_lengthDomain o.T_pos (zero_mem_lengthDomain _ _), linVal_of_zero hβ _ B hk p' 0 _⟩
  · obtain ⟨h4, L⟩ := linSol_of_proj (β := β) hβ hk o.T_pos h3 h1 rfl h2
    obtain ⟨L', -, -⟩ := L.rotate hβ o.T_pos hp
    exact ⟨L'.mem, (linVal_rotate hβ hk o.T_pos L hp).2.trans (congrArg _ h2)⟩

/-- **The core in all coordinates.** -/
theorem mem_linCore_iff (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (r : Ico (0 : ℝ) 1) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ linCore D hγ₀ hβ B hk ↔ ((r : ℝ), p) ∈ corePar o.T ∧ projO hγ₀ hβ B hk ((r : ℝ), p) w = w := by
  have key : ∀ (x x' : D.X.Dec) (y y' : D.Y.Dec) (p p' : Par4) (w w' : (WeightedOrbit.sc o) 0),
      zdLift hγ₀ x' y' (p', w') = zdLift hγ₀ x y (p, w) →
      ((r : ℝ), p) ∈ corePar o.T ∧ projO hγ₀ hβ B hk ((r : ℝ), p) w = w →
      ((r : ℝ), p') ∈ corePar o.T ∧ projO hγ₀ hβ B hk ((r : ℝ), p') w' = w' := by
    intro x x' y y' p p' w w' h h1
    obtain ⟨h2, rfl⟩ := (zdLift_eq_iff hγ₀ _ _ _ _ _ _ _ _).1 h
    exact proj_rotate hγ₀ hβ B hk r.2.1 h2 h1.1 h1.2
  have h1 : zdLift hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)
      ((someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w))).1, (someParam D hγ₀ (zdLift hγ₀ x₀ y₀ (p, w))).2) =
        zdLift hγ₀ x₀ y₀ (p, w) := zdLift_someParam hγ₀ _
  exact ⟨key _ _ _ _ _ _ _ _ h1.symm, key _ _ _ _ _ _ _ _ h1⟩

include hε in
/-- **The image lies in the splicing core.** -/
theorem linZD_mem_linCore {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) :
    (q.1, linZD hγ₀ hβ B hk q.1 q.2) ∈ linCore D hγ₀ hβ B hk := by
  obtain ⟨r, u⟩ := q
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
  have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
  rw [linZD_zdLift hγ₀ hβ B hk hε _ _ r.2.1 hs, mem_linCore_iff]
  exact ⟨linMap_mem_coreDom (x := (((r : ℝ), p), w)) hβ (contDiff_orbitLoop hγ₀) hk hs.1,
    linMap_proj hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := (((r : ℝ), p), w)) r.2.1 hs⟩

include hε in
/-- **The fixed points are the splicing core**: on `coreZSmall`, `linZD r u = u` if and only if `(r, u) ∈ linCore`. -/
theorem linZD_eq_self_iff {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) :
    linZD hγ₀ hβ B hk q.1 q.2 = q.2 ↔ q ∈ linCore D hγ₀ hβ B hk := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := linZD_mem_linCore hγ₀ hβ B hk hε hq
    rwa [h] at this
  · obtain ⟨r, u⟩ := q
    obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) u
    have hs := (mem_coreZSmall_iff hγ₀ hβ _ _ r p w).1 hq
    have h1 := (mem_linCore_iff hγ₀ hβ B hk _ _ r p w).1 h
    have h2 := (linMap_eq_self_iff hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := (((r : ℝ), p), w)) r.2.1 hs).2 h1.2
    have h3 : linO hγ₀ hβ B hk (((r : ℝ), p), w) = (((r : ℝ), p), w) := h2
    refine (linZD_zdLift hγ₀ hβ B hk hε _ _ r.2.1 hs).trans ?_
    rw [h3]

/-! ## 4. Comparison with the coretraction given by an averaging coordinate -/

section Compare

variable {A : AveragingCoordinate (orbitLoop hγ₀)} (hA : A.GoodRadius ε)

include hε in
/-- **`linZD ∘ coreZD = linZD`** where the middle curves are small. -/
theorem linZD_coreZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) (hq' : (q.1, coreZD hγ₀ hβ hA q.1 q.2) ∈ coreZSmall D hγ₀ ε) :
    linZD hγ₀ hβ B hk q.1 (coreZD hγ₀ hβ hA q.1 q.2) = linZD hγ₀ hβ B hk q.1 q.2 :=
  linZD_eq_of_glueBar_eq (q := (q.1, coreZD hγ₀ hβ hA q.1 q.2)) (q' := q) hγ₀ hβ B hk hε hq' hq (glueBar_coreZD hγ₀ hβ hA (coreZSmall_subset hγ₀ hβ hq))

include hε in
/-- **`coreZD ∘ linZD = coreZD`** where the middle curves are small. -/
theorem coreZD_linZD {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ coreZSmall D hγ₀ ε) (hq' : (q.1, linZD hγ₀ hβ B hk q.1 q.2) ∈ coreZSmall D hγ₀ ε) :
    coreZD hγ₀ hβ hA q.1 (linZD hγ₀ hβ B hk q.1 q.2) = coreZD hγ₀ hβ hA q.1 q.2 :=
  coreZD_eq_of_glueBar_eq (q := (q.1, linZD hγ₀ hβ B hk q.1 q.2)) (q' := q) hγ₀ hβ hA hq' hq (glueBar_linZD hγ₀ hβ B hk hε hq)

end Compare

/-! ## 5. The choices exist -/

/-- **The choices exist**: for every parametrization `γ₀` in the class of a weighted periodic orbit in `ℝᴺ` there are an averaging coordinate, a
`PhaseNorm`, and a radius `ε` for both coretractions. -/
theorem nonempty_linData : (o.k : ℤ) ≠ 0 ∧ ∃ (A : AveragingCoordinate (orbitLoop hγ₀)) (B : PhaseNorm (orbitLoop hγ₀)) (ε : ℝ),
    A.GoodRadius ε ∧ PhaseRadius (contDiff_orbitLoop hγ₀) B o.k ε := by
  have hi : Function.Injective (orbitLoop hγ₀) := (o.isLoopEmbedding hγ₀).inj
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  obtain ⟨B⟩ := nonempty_phaseNorm (contDiff_orbitLoop hγ₀) hi
  obtain ⟨ε₀, h0⟩ := A.exists_goodRadius
  obtain ⟨ε, h1, h2⟩ := exists_phaseRadius (contDiff_orbitLoop hγ₀) B o.k hi h0.1
  exact ⟨by have := o.one_le_k; omega, A, B, ε, h0.mono h2.pos h1, h2⟩

end SFT.Filler
