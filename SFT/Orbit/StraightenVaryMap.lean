import SFT.Orbit.StraightenVary
import SFT.Orbit.StraightenLimit
import GWMemoir.General.GluingConstantSmooth

/-!
# The straightening of a glued element in a coordinate which varies

The setting is that of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B: `Y` is the M-polyfold of the glued and nodal elements at one periodic orbit, `ρ_L` the
straightening of the maps on the punctured disk at the depth `L`.  Let `Γ₁`, `Γ₂` be two families of maps of the disk (`DiscFamily`) with a finite-dimensional parameter `w`,
and let `λ : Y → W` be sc-smooth near the elements under consideration.  The map of this file is

  `κ(y) = ρ_L(ũ^x ∘ G¹_w) ∘ G²_w`,  `w = λ(y)`,

with values in the space `EndX` for the fixed coordinate `z`.

* `lowX`: the lower part of an element of `Y`; `longNeck K`: the elements with neck length `> 2K + 8`, and all nodal elements.
* **`kapV`**, `kapV_node`, **`kapV_glueBar`**: `κ(⊕̄(r, u)) = ρ_L(ũ^x ∘ G¹_w) ∘ G²_w`, for `r = 0` and for `r > 0`.
* **`isScSmoothOn_kapV`**: `κ` is sc-smooth on an open set, also at `r = 0`.  `eventually_node_mem_kapVDom`: this set contains every nodal element if `L` is large.
* `kapV_visible`, `kapV_cylinder`: `κ(y)` is `ũ^x ∘ G¹_w ∘ G²_w` where `s(G²_w(z)) ≤ L + 1`, and a trivial cylinder in the coordinate `G²_w` where `s(G²_w(z)) ≥ L + 3`.
* **`isScSmoothMap_neckC`**: the gluing constant `c = e^{-2π(R + iϑ)}` (`c = 0` at nodal elements) is sc-smooth on `Y`.  So `w` may contain `c`.  This is the case of coordinates of the
  neck which depend on `z` and on `c/z`.

Two cases.  For `G² = (G¹)⁻¹` the map `κ(y)` is `ũ^x` for `s_w ≤ L + 1` and a trivial cylinder in the coordinate `G²_w(z)` beyond; the domain is not changed.  For `G² = id` the lower part
is closed by a disk with the coordinate `(G¹_w)⁻¹(z)`, which becomes the fixed coordinate of `EndX`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-! ## 1. The lower part and the gluing constant -/

section Lower

/-- The lower part of an element of `Y` (`ũ^x` at nodal elements, the lower part of the coretraction at glued ones). -/
def lowX (y : YD D o hβ) : EndX D o := Sum.elim (fun u => resX u) (fun z => resX (corH hβ hγ₀ x₀ y₀ z).2) y

/-- The elements with neck length `> 2K + 8`, and all nodal elements. -/
def longNeck (K : ℝ) : Set (YD D o hβ) := {y | Sum.elim (fun _ => True) (fun z : XD D o hβ => 2 * K + 8 < expProfile (XDot.par hβ z.2).abs) y}

lemma node_mem_longNeck (K : ℝ) (u : ZD D o) : YD.node hβ u ∈ longNeck (D := D) (o := o) hβ K := trivial

lemma glueBar_mem_longNeck_iff {K : ℝ} (hK : 0 < K) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) :
    glueBar hβ q ∈ longNeck hβ K ↔ ‖GluePar.coord x₀ y₀ (aBar q)‖ < ‖depthPar (K + 4)‖ := by
  rw [GluePar.norm_coord]
  rcases q.1.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm, (abs_aBar_eq_zero_iff hq).2 h.symm]
    exact ⟨fun _ => norm_pos_iff.2 (depthPar_ne (by linarith)), fun _ => node_mem_longNeck hβ K q.2⟩
  · have hq' : q ∈ vPos D o := ⟨hq, h⟩
    have e : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ hq'
    have h0 : 0 < (aBar q).abs := lt_of_le_of_ne (gluePar_abs_nonneg _) (abs_aBar_ne hq').symm
    rw [glueBar_glued hβ h, ← lt_expProfile_iff (by linarith) h0]
    change 2 * K + 8 < expProfile (XDot.par hβ (gluePos hβ q).2).abs ↔ _
    rw [e, show 2 * K + 8 = 2 * (K + 4) by ring]

theorem isOpen_longNeck {K : ℝ} (hK : 0 < K) : IsOpen (longNeck (D := D) (o := o) hβ K) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  have h1 : ContinuousOn (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖GluePar.coord x₀ y₀ (aBar q)‖) (vSet D o) := (isScSmoothOn_coord_aBar x₀ y₀).continuousOn.norm
  refine (isOpen_yd_iff hβ).2 ?_
  have e : (fun p : vSet D o => glueBar hβ p.1) ⁻¹' longNeck hβ K = Subtype.val ⁻¹'
      (vSet D o ∩ (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖GluePar.coord x₀ y₀ (aBar q)‖) ⁻¹' Iio ‖depthPar (K + 4)‖) := by
    ext p
    exact (glueBar_mem_longNeck_iff hβ x₀ y₀ hK p.2).trans ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩
  rw [e]
  exact (h1.isOpen_inter_preimage isOpen_vSet isOpen_Iio).preimage continuous_subtype_val

/-- On long necks the lower part of `⊕̄(r, u)` is `ũ^x` for `s ≤ K + 3`. -/
lemma lowX_glueBar {K : ℝ} (hK : 0 < K) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) (h : glueBar hβ q ∈ longNeck hβ K) {p : HalfP} (hp : p.1.1 ≤ K + 3) :
    (lowX hβ hγ₀ x₀ y₀ (glueBar hβ q)).1 (sigmaP x₀ p) = (resX q.2).1 (sigmaP x₀ p) := by
  rcases q.1.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm]; rfl
  · have hq' : q ∈ vPos D o := ⟨hq, h0⟩
    have e : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ hq'
    rw [glueBar_glued hβ h0] at h ⊢
    have h1 : 2 * K + 8 < expProfile (XDot.par hβ (gluePos hβ q).2).abs := h
    rw [e] at h1
    exact corH_gluePos_fst hβ hγ₀ x₀ y₀ hq' p (by linarith) (by linarith)

/-- On long necks the lower part of a glued element is its map, for `s ≤ K + 3`. -/
lemma lowX_glued {K : ℝ} {z : XD D o hβ} (hz : YD.glued hβ z ∈ longNeck hβ K) {p : HalfP} (hp : p.1.1 ≤ K + 3)
    (h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs) :
    (lowX hβ hγ₀ x₀ y₀ (YD.glued hβ z)).1 (sigmaP x₀ p) = XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h) := by
  have h1 : 2 * K + 8 < expProfile (XDot.par hβ z.2).abs := hz
  exact corH_agree_fst hβ hγ₀ x₀ y₀ z p h (by linarith)

/-- **The gluing constant** `c = e^{-2π(R + iϑ)}` of a glued element, and `0` at the nodal elements. -/
def neckC (y : YD D o hβ) : ℂ := Sum.elim (fun _ => 0) (fun z => gluingConst (GluePar.coord x₀ y₀ (XDot.par hβ z.2))) y

@[simp] lemma neckC_node (u : ZD D o) : neckC hβ x₀ y₀ (YD.node hβ u) = 0 := rfl

lemma neckC_glueBar {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) : neckC hβ x₀ y₀ (glueBar hβ q) = gluingConst (GluePar.coord x₀ y₀ (aBar q)) := by
  rcases q.1.2.1.eq_or_lt with h | h
  · have e : GluePar.coord x₀ y₀ (aBar q) = 0 := by rw [← norm_eq_zero, GluePar.norm_coord]; exact (abs_aBar_eq_zero_iff hq).2 h.symm
    rw [glueBar_node hβ h.symm, neckC_node, e, gluingConst_zero]
  · have e : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ ⟨hq, h⟩
    rw [glueBar_glued hβ h, ← e]; rfl

/-- **The gluing constant is sc-smooth on `Y`**, also at the nodal elements. -/
theorem isScSmoothMap_neckC : (yPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) (neckC hβ x₀ y₀) := by
  refine (isScSmoothOn_yd_iff hβ isOpen_univ).2 ?_
  rw [preimage_univ, inter_univ]
  exact (IsScSmoothOn.comp (isScSmoothOn_const_const isOpen_univ contDiff_gluingConst.contDiffOn) (isScSmoothOn_coord_aBar x₀ y₀) (mapsTo_univ _ _)).congr
    fun q hq => (neckC_glueBar hβ x₀ y₀ hq).symm

end Lower

/-! ## 2. The map -/

section Map

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {O : Set W} (Γ₁ Γ₂ : DiscFamily W O) (lam : YD D o hβ → W) (L K : ℝ)

/-- **The family `G_w` moves points of depth `≤ L + 3` to points of depth `≤ K + 3`.** -/
def DiscFamily.Reach (Γ : DiscFamily W O) (L K : ℝ) : Prop := ∀ w ∈ O, ∀ p : HalfP, p.1.1 ≤ L + 3 → (discMov Γ w p).1.1 ≤ K + 3

/-- **The straightening** `κ(y) = ρ_L(ũ^x ∘ G¹_w) ∘ G²_w`, `w = λ(y)`. -/
def kapV (y : YD D o hβ) : EndX D o := chg Γ₂ x₀ (lam y) (rhoX hβ hγ₀ A x₀ L (chg Γ₁ x₀ (lam y) (lowX hβ hγ₀ x₀ y₀ y)))

@[simp] theorem kapV_node (u : ZD D o) : kapV hβ hγ₀ A x₀ y₀ Γ₁ Γ₂ lam L (YD.node hβ u) =
    chg Γ₂ x₀ (lam (YD.node hβ u)) (rhoX hβ hγ₀ A x₀ L (chg Γ₁ x₀ (lam (YD.node hβ u)) (resX u))) := rfl

/-- **The domain**: `y ∈ V`, `λ(y) ∈ O`, a long neck, and the loop of `ũ^x ∘ G¹_w` at the depth `L` in the domain of the averages. -/
def kapVDom (V : Set (YD D o hβ)) : Set (YD D o hβ) :=
  {y | y ∈ V ∧ lam y ∈ O ∧ y ∈ longNeck hβ K ∧ chg Γ₁ x₀ (lam y) (lowX hβ hγ₀ x₀ y₀ y) ∈ domX hγ₀ A x₀ L}

variable {Γ₁ Γ₂ lam L K} (hO : IsOpen O) (hδ : ∀ m, o.δ m < 2 * Real.pi)

include hO hδ in
/-- `ũ^x ∘ G_w` for `s ≤ L + 3` depends on `ũ^x` for `s ≤ K + 3` only. -/
lemma chg_congr_of_reach (hR : Γ₁.Reach L K) {w : W} (hw : w ∈ O) {v v' : EndX D o} (h : ∀ p : HalfP, p.1.1 ≤ K + 3 → v.1 (sigmaP x₀ p) = v'.1 (sigmaP x₀ p))
    {p : HalfP} (hp : p.1.1 ≤ L + 3) : (chg Γ₁ x₀ w v).1 (sigmaP x₀ p) = (chg Γ₁ x₀ w v').1 (sigmaP x₀ p) := by
  rw [chg_apply x₀ hO hδ hw, chg_apply x₀ hO hδ hw]
  exact h _ (hR w hw p hp)

include hO hδ in
/-- **`κ(⊕̄(r, u)) = ρ_L(ũ^x ∘ G¹_w) ∘ G²_w`**, for `r = 0` and for `r > 0`. -/
theorem kapV_glueBar (hL : 0 < L) (hK : 0 < K) (hR : Γ₁.Reach L K) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) (hw : lam (glueBar hβ q) ∈ O)
    (h : glueBar hβ q ∈ longNeck hβ K) : kapV hβ hγ₀ A x₀ y₀ Γ₁ Γ₂ lam L (glueBar hβ q) =
      chg Γ₂ x₀ (lam (glueBar hβ q)) (rhoX hβ hγ₀ A x₀ L (chg Γ₁ x₀ (lam (glueBar hβ q)) (resX q.2))) :=
  congrArg (chg Γ₂ x₀ _) (rhoX_congr hβ hγ₀ A x₀ hL fun _ hp =>
    chg_congr_of_reach x₀ hO hδ hR hw (fun _ hp' => lowX_glueBar hβ hγ₀ x₀ y₀ hK hq h hp') hp)

include hO hδ in
/-- **The visible part**: `κ(y) = ũ^x ∘ G¹_w ∘ G²_w` where `s(G²_w(z)) ≤ L + 1`. -/
theorem kapV_visible (hL : 0 < L) {y : YD D o hβ} (hw : lam y ∈ O) {p : HalfP} (hp : (discMov Γ₂ (lam y) p).1.1 ≤ L + 1) :
    (kapV hβ hγ₀ A x₀ y₀ Γ₁ Γ₂ lam L y).1 (sigmaP x₀ p) =
      (lowX hβ hγ₀ x₀ y₀ y).1 (sigmaP x₀ (discMov Γ₁ (lam y) (discMov Γ₂ (lam y) p))) := by
  rw [kapV, chg_apply x₀ hO hδ hw, rhoX_of_le hβ hγ₀ A x₀ hL _ hp, chg_apply x₀ hO hδ hw]

include hO hδ in
/-- **The end**: `κ(y)` is a trivial cylinder in the coordinate `G²_w(z)` where `s(G²_w(z)) ≥ L + 3`. -/
theorem kapV_cylinder (hL : 0 < L) {y : YD D o hβ} (hw : lam y ∈ O) : ∃ (c : ℝ) (m : S1), ∀ p : HalfP, L + 3 ≤ (discMov Γ₂ (lam y) p).1.1 →
    (kapV hβ hγ₀ A x₀ y₀ Γ₁ Γ₂ lam L y).1 (sigmaP x₀ p) = orbQ o γ₀ c m (discMov Γ₂ (lam y) p).1.1 (discMov Γ₂ (lam y) p).2 :=
  ⟨_, _, fun p hp => by rw [kapV, chg_apply x₀ hO hδ hw]; exact rhoX_of_ge hβ hγ₀ A x₀ hL _ hp⟩

variable {V : Set (YD D o hβ)} (hlam : (yPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const W)) lam V)

include hO hδ hlam in
/-- The function `(r, u) ↦ ũ^x ∘ G¹_w` on the parameters, and its domain. -/
lemma isScSmoothOn_chg_lam (hK : 0 < K) : IsOpen {q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K} ∧
    (izPolyfold D o).IsScSmoothOn (scPolyfold (ScBanach.const W)) (fun q => lam (glueBar hβ q))
      {q | q ∈ vSet D o ∧ glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K} ∧
    (izPolyfold D o).IsScSmoothOn (endXPolyfold D o) (fun q => chg Γ₁ x₀ (lam (glueBar hβ q)) (resX q.2))
      {q | q ∈ vSet D o ∧ glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K} := by
  have h1 := (isScSmoothOn_yd_iff hβ hlam.isOpen).1 hlam
  have hc := h1.continuousOn
  have h2 : IsOpen (vSet D o ∩ glueBar hβ ⁻¹' longNeck hβ K) :=
    (continuousOn_iff_continuous_domRestrict.2 (continuous_glueBar hβ)).isOpen_inter_preimage isOpen_vSet (isOpen_longNeck hβ hK)
  have h3 := (hc.isOpen_inter_preimage h1.isOpen hO).inter h2
  have e : (vSet D o ∩ glueBar hβ ⁻¹' V ∩ (lam ∘ glueBar hβ) ⁻¹' O) ∩ (vSet D o ∩ glueBar hβ ⁻¹' longNeck hβ K) =
      {q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K} :=
    Set.ext fun q => ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.2⟩, fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, ⟨h.1, h.2.2.2⟩⟩⟩
  rw [e] at h3
  have h4 := h1.mono h3 fun q hq => ⟨hq.1, hq.2.1⟩
  have h5 : (izPolyfold D o).IsScSmoothMap (endXPolyfold D o) (fun q => resX q.2) :=
    IsScSmoothOn.comp isScSmoothMap_resX (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  exact ⟨h3, h4, IsScSmoothOn.comp (isScSmoothOn_chg D x₀ hO hδ (Γ := Γ₁)) (IsScSmoothOn.prodMk h4 (h5.mono h3 (subset_univ _))) fun q hq => hq.2.2.1⟩

include hO hδ in
/-- The domain in the parameters `(r, u)`. -/
lemma glueBar_mem_kapVDom_iff (hL : 0 < L) (hK : 0 < K) (hR : Γ₁.Reach L K) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) :
    glueBar hβ q ∈ kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V ↔ (glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K) ∧
      chg Γ₁ x₀ (lam (glueBar hβ q)) (resX q.2) ∈ domX hγ₀ A x₀ L := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  rw [and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hw => and_congr_right fun hl => ?_
  have h := (loopAt_congr x₀ hL.le (v := chg Γ₁ x₀ (lam (glueBar hβ q)) (lowX hβ hγ₀ x₀ y₀ (glueBar hβ q))) (v' := chg Γ₁ x₀ (lam (glueBar hβ q)) (resX q.2))
    fun p hp => chg_congr_of_reach x₀ hO hδ hR hw (fun _ hp' => lowX_glueBar hβ hγ₀ x₀ y₀ hK hq hl hp') (by linarith)).1
  change loopAt x₀ L _ ∈ degreeLoops A.toFun A.domain o.k ↔ loopAt x₀ L _ ∈ degreeLoops A.toFun A.domain o.k
  rw [h]

include hO hδ hlam in
theorem isOpen_kapVDom (hL : 26 ≤ L) (hK : 0 < K) (hR : Γ₁.Reach L K) : IsOpen (kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V) := by
  obtain ⟨h1, -, h3⟩ := isScSmoothOn_chg_lam hβ x₀ (Γ₁ := Γ₁) hO hδ hlam hK
  have h4 := h3.continuousOn.isOpen_inter_preimage h1 (isOpen_domX hγ₀ A x₀ hL)
  refine (isOpen_yd_iff hβ).2 ?_
  have e : (fun p : vSet D o => glueBar hβ p.1) ⁻¹' kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V = Subtype.val ⁻¹'
      ({q : Ico (0 : ℝ) 1 × ZD D o | q ∈ vSet D o ∧ glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K} ∩
        (fun q => chg Γ₁ x₀ (lam (glueBar hβ q)) (resX q.2)) ⁻¹' domX hγ₀ A x₀ L) := by
    ext p
    exact (glueBar_mem_kapVDom_iff hβ hγ₀ A x₀ y₀ hO hδ (by linarith) hK hR p.2).trans ⟨fun h => ⟨⟨p.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [e]
  exact h4.preimage continuous_subtype_val

include hO hδ hlam in
/-- **The straightening in a coordinate which varies is sc-smooth**, the nodal elements included, for `L ≥ 26` and weights `δ_m < 2π`. -/
theorem isScSmoothOn_kapV (hL : 26 ≤ L) (hK : 0 < K) (hR : Γ₁.Reach L K) :
    (yPolyfold D o hβ).IsScSmoothOn (endXPolyfold D o) (kapV hβ hγ₀ A x₀ y₀ Γ₁ Γ₂ lam L) (kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V) := by
  have hL0 : 0 < L := by linarith
  have hop := isOpen_kapVDom hβ hγ₀ A x₀ y₀ hO hδ hlam hL hK hR
  refine (isScSmoothOn_yd_iff hβ hop).2 ?_
  obtain ⟨h1, h2, h3⟩ := isScSmoothOn_chg_lam hβ x₀ (Γ₁ := Γ₁) hO hδ hlam hK
  have hU : IsOpen (vSet D o ∩ glueBar hβ ⁻¹' kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V) :=
    (continuousOn_iff_continuous_domRestrict.2 (continuous_glueBar hβ)).isOpen_inter_preimage isOpen_vSet hop
  have hs : ∀ q ∈ vSet D o ∩ glueBar hβ ⁻¹' kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V, (glueBar hβ q ∈ V ∧ lam (glueBar hβ q) ∈ O ∧ glueBar hβ q ∈ longNeck hβ K) ∧
      chg Γ₁ x₀ (lam (glueBar hβ q)) (resX q.2) ∈ domX hγ₀ A x₀ L := fun q hq => (glueBar_mem_kapVDom_iff hβ hγ₀ A x₀ y₀ hO hδ hL0 hK hR hq.1).1 hq.2
  have h4 := IsScSmoothOn.comp (isScSmoothOn_rhoX hβ hγ₀ A x₀ hL) (h3.mono hU fun q hq => ⟨hq.1, (hs q hq).1⟩) fun q hq => (hs q hq).2
  have h5 := IsScSmoothOn.prodMk (h2.mono hU fun q hq => ⟨hq.1, (hs q hq).1⟩) h4
  refine (IsScSmoothOn.comp (isScSmoothOn_chg D x₀ hO hδ (Γ := Γ₂)) h5 fun q hq => (hs q hq).1.2.1).congr fun q hq => ?_
  exact (kapV_glueBar hβ hγ₀ A x₀ y₀ hO hδ hL0 hK hR hq.1 (hs q hq).1.2.1 (hs q hq).1.2.2).symm

/-- **Every nodal element `(0, u)` with `λ(0, u) ∈ O` is in the domain for all large `L`.**  The map `ũ^y` is arbitrary; the number `K` does not matter. -/
theorem eventually_node_mem_kapVDom {u : ZD D o} (hu : YD.node hβ u ∈ V) (hw : lam (YD.node hβ u) ∈ O) :
    ∀ᶠ L in atTop, ∀ K, YD.node hβ u ∈ kapVDom hβ hγ₀ A x₀ y₀ Γ₁ lam L K V :=
  ((eventually_mem_domX hγ₀ A x₀ (chg Γ₁ x₀ (lam (YD.node hβ u)) (resX u))).curry).mono fun _ h _ => ⟨hu, hw, node_mem_longNeck hβ _ u, h.self_of_nhds⟩

end Map

end SFT
