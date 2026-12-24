import SFT.Orbit.OrbitPolyfold

/-!
# The M-polyfold `Y` does not depend on the cut-off function

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.22 (2) (= 3.64 (2)); blueprint 13.1.

* **`gluedFun_of_agree`**, **`gluePos_of_agree`**: let `z = (r, (a, w)) ∈ X` and `(r, u) ∈ V` with `a(r, u) = a`.  If `u^x = w` for `s ≤ R/2 + 1` and
  `u^y = (-φ(r)) ∗ w` for `-s' ≤ R/2 + 1`, then `⊕̄(r, u) = z`, for every cut-off function `β`.
* `corK_agree_fst`, `corK_agree_snd`, `corH_agree_fst`, `corH_agree_snd`: `H` and `K` have this property.
* `cutoffChange hβ hβ'`: the identity of the set `Y`, from the structure for `β` to the structure for `β'`.  In the text the set `Y` does
  not depend on `β`; here the type carries `β` in its name, because the topology and the structure are defined with `β`.
* `cutoffChange_corK`, `cutoffChange_corHY`: the identity of `Y` is `⊕̄' ∘ K` on `W` and `⊕̄' ∘ H` on `X`.
* **`isScDiffeoOn_cutoffChange`**: the identity of `Y` is an sc-diffeomorphism.

The proof in the text shows that `H' ∘ ⊕̄` and `K' ∘ ⊕̄` are sc-smooth, with the Fundamental Lemma.  With the factorization through `K` and `H`
only the sc-smoothness of `⊕̄'`, `K` and `H` is needed.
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

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {γ₀ : S1 → RN N}
  (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-! ## 1. Pairs which agree with `w` up to the middle of the neck -/

lemma tShift_tShift_neg (c : ℝ) (w : Tgt N) : tShift c (tShift (-c) w) = w := Prod.ext (neg_add_cancel_right _ _) rfl

lemma tShift_neg_tShift (c : ℝ) (w : Tgt N) : tShift (-c) (tShift c w) = w := Prod.ext (add_neg_cancel_right _ _) rfl

include hβ in
/-- **The glued map of a pair which agrees with `w`** on `s ≤ R/2 + 1` and on `-s' ≤ R/2 + 1` is `w`. -/
theorem gluedFun_of_agree {q : Ico (0 : ℝ) 1 × ZD D o} {a : D.GluePar} (ha0 : a.abs ≠ 0) (ha : aBar q = a)
    {w : D.X.Pt × D.Y.Pt → Tgt N} (hw : ∀ z ∉ Z a, w z = 0)
    (hx : ∀ (p : HalfP) (h : p.1.1 ≤ expProfile a.abs), p.1.1 ≤ expProfile a.abs / 2 + 1 →
      q.2.1.1 (sigmaP x₀ p) = w (zPt x₀ y₀ a p h))
    (hy : ∀ (p : HalfN) (h : -expProfile a.abs ≤ p.1.1), -p.1.1 ≤ expProfile a.abs / 2 + 1 →
      q.2.1.2.2 (sigmaN y₀ p) = tShift (-expProfile q.1) (w (zPtN x₀ y₀ a p h))) : gluedFun β q = w := by
  rw [gluedFun, ha]
  refine ext_twoPt ha0 (fun _ h => glueFun_of_notMem h) hw x₀ y₀ fun p hp => ?_
  rw [glueFun_twoPt β ha0]
  set R := expProfile a.abs with hR
  set θ : S1 := (glTwist (GluePar.coord x₀ y₀ a) : S1) with hθ
  set v := w (twoPt x₀ y₀ p (lowPt R θ p hp)) with hv
  have h1 : β (p.1.1 - R / 2) • q.2.1.1 (sigmaP x₀ p) = β (p.1.1 - R / 2) • v := by
    rcases le_or_gt p.1.1 (R / 2 + 1) with h | h
    · rw [hx p hp h]; rfl
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_smul]
  have h0 : -R ≤ (lowPt R θ p hp).1.1 := by
    change -R ≤ p.1.1 - R
    have : (0 : ℝ) ≤ p.1.1 := p.1.2
    linarith
  have h2 : β (-(p.1.1 - R / 2)) • tShift (expProfile q.1) (q.2.1.2.2 (sigmaN y₀ (lowPt R θ p hp))) = β (-(p.1.1 - R / 2)) • v := by
    rcases le_or_gt (-(p.1.1 - R)) (R / 2 + 1) with h | h
    · rw [hy (lowPt R θ p hp) h0 h, tShift_tShift_neg, zPtN, upPt_lowPt hp h0]
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_smul]
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  rw [← add_smul, add_comm (β _), hβ.symm, one_smul]

/-- **The gluing of a pair which agrees with `w`** on `s ≤ R/2 + 1` and on `-s' ≤ R/2 + 1`. -/
theorem gluePos_of_agree {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vPos D o) (z : XD D o hβ) (hr : (q.1 : ℝ) = z.1)
    (ha : aBar q = XDot.par hβ z.2)
    (hx : ∀ (p : HalfP) (h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs), p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1 →
      q.2.1.1 (sigmaP x₀ p) = XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h))
    (hy : ∀ (p : HalfN) (h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1), -p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1 →
      q.2.1.2.2 (sigmaN y₀ p) = tShift (-expProfile z.1) (XDot.map hβ z.2 (zPtN x₀ y₀ (XDot.par hβ z.2) p h))) :
    gluePos hβ q = z := by
  refine Prod.ext (Subtype.ext ((coe_posPart hq.2).trans hr)) (XDot.ext' hβ ((par_gluedPt hβ hq).trans ha) ?_)
  exact (map_gluedPt hβ hq).trans (gluedFun_of_agree hβ x₀ y₀ (XDot.abs_ne hβ z.2) ha (XDot.map_zero hβ z.2) hx
    fun p h h' => by rw [hr]; exact hy p h h')

/-! ## 2. The coretractions -/

lemma agree_aux {b : ℝ} {Q v : Tgt N} (hb : β b = 1) : Q + β b • (v - Q) = v := by rw [hb, one_smul, add_sub_cancel]

lemma corK_agree_fst {z : XD D o hβ} (hz : YD.glued hβ z ∈ wSet hβ hγ₀ A) (p : HalfP)
    (h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs) (h' : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1) :
    (corK hβ hγ₀ A (YD.glued hβ z)).2.1.1 (sigmaP x₀ p) = XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h) := by
  rw [corK_fst hβ hγ₀ A x₀ y₀ hz p, dif_pos h]
  exact agree_aux (hβ.one_of_le _ (by linarith))

lemma corK_agree_snd {z : XD D o hβ} (hz : YD.glued hβ z ∈ wSet hβ hγ₀ A) (p : HalfN)
    (h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1) (h' : -p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1) :
    (corK hβ hγ₀ A (YD.glued hβ z)).2.1.2.2 (sigmaN y₀ p) =
      tShift (-expProfile z.1) (XDot.map hβ z.2 (zPtN x₀ y₀ (XDot.par hβ z.2) p h)) := by
  rw [corK_snd hβ hγ₀ A x₀ y₀ hz p, dif_pos h]
  exact agree_aux (hβ.one_of_le _ (by linarith))

lemma corH_agree_fst (z : XD D o hβ) (p : HalfP)
    (h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs) (h' : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1) :
    (corH hβ hγ₀ x₀ y₀ z).2.1.1 (sigmaP x₀ p) = XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h) := by
  rw [corH_fst hβ hγ₀ x₀ y₀ z p, dif_pos h]
  exact agree_aux (hβ.one_of_le _ (by linarith))

lemma corH_agree_snd (z : XD D o hβ) (p : HalfN)
    (h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1) (h' : -p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1) :
    (corH hβ hγ₀ x₀ y₀ z).2.1.2.2 (sigmaN y₀ p) =
      tShift (-expProfile z.1) (XDot.map hβ z.2 (zPtN x₀ y₀ (XDot.par hβ z.2) p h)) := by
  rw [corH_snd hβ hγ₀ x₀ y₀ z p, dif_pos h]
  exact congrArg _ (agree_aux (hβ.one_of_le _ (by linarith)))

/-! ## 3. The change of the cut-off function -/

/-- The point `(r, (a, w))` of `X`, for the structure defined with `β'`. -/
def cutoffChangeX (z : XD D o hβ) : XD D o hβ' :=
  (z.1, XDot.mk' hβ' (XDot.par hβ z.2) (XDot.map hβ z.2) (XDot.abs_ne hβ z.2) (XDot.map_zero hβ z.2) (XDot.memH3 hβ z.2))

/-- **The identity of the set `Y`**: `(0, u) ↦ (0, u)`, `(r, (a, w)) ↦ (r, (a, w))`, from the structure for `β` to the structure for `β'`. -/
def cutoffChange (y : YD D o hβ) : YD D o hβ' := Sum.elim (YD.node hβ') (fun z => YD.glued hβ' (cutoffChangeX hβ hβ' z)) y

@[simp] lemma cutoffChange_node (u : ZD D o) : cutoffChange hβ hβ' (YD.node hβ u) = YD.node hβ' u := rfl

@[simp] lemma cutoffChange_glued (z : XD D o hβ) :
    cutoffChange hβ hβ' (YD.glued hβ z) = YD.glued hβ' (cutoffChangeX hβ hβ' z) := rfl

lemma cutoffChange_cutoffChange (y : YD D o hβ) : cutoffChange hβ' hβ (cutoffChange hβ hβ' y) = y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z => rfl

/-- On `W` the identity of `Y` is `⊕̄' ∘ K`. -/
theorem cutoffChange_corK {y : YD D o hβ} (hy : y ∈ wSet hβ hγ₀ A) :
    glueBar hβ' (corK hβ hγ₀ A y) = cutoffChange hβ hβ' y := by
  induction y using YD.ind with
  | h0 u => exact glueBar_node hβ' (p := (⟨0, le_rfl, one_pos⟩, u)) rfl
  | h1 z =>
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    have hr : ((corK hβ hγ₀ A (YD.glued hβ z)).1 : ℝ) = z.1 := congrArg Subtype.val (rBar_corK hβ hγ₀ A (YD.glued hβ z))
    have hq : corK hβ hγ₀ A (YD.glued hβ z) ∈ vPos D o := ⟨corK_mem_vSet hβ hγ₀ A _, by rw [hr]; exact z.1.2.1⟩
    rw [glueBar_glued hβ' hq.2]
    exact congrArg (YD.glued hβ') (gluePos_of_agree hβ' x₀ y₀ hq (cutoffChangeX hβ hβ' z) hr (aBar_corK hβ hγ₀ A _)
      (corK_agree_fst hβ hγ₀ A x₀ y₀ hy) (corK_agree_snd hβ hγ₀ A x₀ y₀ hy))

/-- On `X` the identity of `Y` is `⊕̄' ∘ H`. -/
theorem cutoffChange_corHY {y : YD D o hβ} (hy : y ∈ range (YD.glued hβ)) :
    glueBar hβ' (corHY hβ hγ₀ x₀ y₀ y) = cutoffChange hβ hβ' y := by
  obtain ⟨z, rfl⟩ := hy
  have hq := corH_mem hβ hγ₀ x₀ y₀ z
  rw [corHY_glued, glueBar_glued hβ' hq.2]
  exact congrArg (YD.glued hβ') (gluePos_of_agree hβ' x₀ y₀ hq (cutoffChangeX hβ hβ' z) rfl (aBar_corH hβ hγ₀ x₀ y₀ z)
    (corH_agree_fst hβ hγ₀ x₀ y₀ z) (corH_agree_snd hβ hγ₀ x₀ y₀ z))

/-- The identity of `Y` is sc-smooth from the structure for `β` to the structure for `β'`. -/
theorem isScSmoothMap_cutoffChange : (yPolyfold D o hβ).IsScSmoothMap (yPolyfold D o hβ') (cutoffChange hβ hβ') := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  refine isScSmoothOn_into_yd hβ' isOpen_univ fun y _ => ?_
  rcases (wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y) with h | h
  · exact ⟨_, _, h, isScSmoothOn_corK hβ hγ₀ A, fun y hy => ⟨corK_mem_vSet hβ hγ₀ A y, cutoffChange_corK hβ hβ' hγ₀ A hy⟩⟩
  · exact ⟨_, _, h, isScSmoothOn_corHY hβ hγ₀ (Classical.arbitrary _) (Classical.arbitrary _),
      fun y hy => ⟨(corHY_mem hβ hγ₀ _ _ y).1, cutoffChange_corHY hβ hβ' hγ₀ _ _ hy⟩⟩

/-- **Theorem 3.22 (2)**: the M-polyfold structure of `Y` does not depend on the cut-off function; the identity of the set `Y` is an
sc-diffeomorphism between the structures for `β` and `β'`. -/
theorem isScDiffeoOn_cutoffChange : (yPolyfold D o hβ).IsScDiffeoOn (yPolyfold D o hβ') (cutoffChange hβ hβ')
    (cutoffChange hβ' hβ) univ univ :=
  ⟨isScSmoothMap_cutoffChange hβ hβ', isScSmoothMap_cutoffChange hβ' hβ, mapsTo_univ _ _, mapsTo_univ _ _,
    fun y _ => cutoffChange_cutoffChange hβ hβ' y, fun y _ => cutoffChange_cutoffChange hβ' hβ y⟩

/-- The topology of `Y` does not depend on the cut-off function. -/
def cutoffHomeo : YD D o hβ ≃ₜ YD D o hβ' where
  toFun := cutoffChange hβ hβ'
  invFun := cutoffChange hβ' hβ
  left_inv := cutoffChange_cutoffChange hβ hβ'
  right_inv := cutoffChange_cutoffChange hβ' hβ
  continuous_toFun := continuousOn_univ.1 (isScSmoothMap_cutoffChange hβ hβ').continuousOn
  continuous_invFun := continuousOn_univ.1 (isScSmoothMap_cutoffChange hβ' hβ).continuousOn

end SFT
