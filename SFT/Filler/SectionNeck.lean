import SFT.Building.PairCoretraction
import SFT.Building.CRNodes
import SFT.Filler.LinearLocal

/-!
# The two coretractions on a neck: halves equal to the glued map, and the splicing of the filler

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.53, Lemmas 3.54 and 3.55;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

On a neck there are two sc-smooth coretractions which do not change the glued map. For the first, `ifCo` and `nodeCo` of `PairCoretraction.lean`, the two halves of the new element are equal to the glued
map for `s ≤ R/2 + 1`; it is the one which is used for maps into a submanifold. For the second the fixed points are the points of the splicing core `{π_a h = h}` with which the filler is defined.

* `ifLin`: the second one at a periodic orbit, from `linMap`. `ifX_ifLin`, `ifY_ifLin`: the element does not change for `s ≤ R/2 - 1`. `ifNeck_ifLin`, `ifLin_congr`: the glued map does not change and
  determines the image. `ifLin_eq_self_iff`: the fixed points.
* `ndNeck`, `ndLin`: the second one at a node, `(b, h) ↦ (b + λ_a(h), π_a h)`, where `λ_a(h)` is the mean over the middle loop. `nodeX_ndLin`, `nodeY_ndLin`, `nodeZ_ndLin`, `ndLin_congr`,
  `ndLin_eq_self_iff`, `isScSmooth_ndLin`: the same statements.
* **`ifLin_local`**, **`ifProj_local`**, **`ndLin_local`**, **`ndProj_local`**: the image and the property `π_a h = h` depend only on the neck away from the ends `s < s₁`, `s₁ ≤ R/2 - 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff F3 HalfP HalfN)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. At a periodic orbit -/

section Iface

variable {N : ℕ} {o : WOrbitRN N} {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) {β : ℝ → ℝ} (hβ : IsCutoff β) (B : PhaseNorm (orbitLoop hγ₀)) (hk : (o.k : ℤ) ≠ 0)

/-- **The element `(P', h')` of the splicing core with the same glued map.** -/
def ifLin (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : W4 × (WeightedOrbit.sc o) 0 :=
  ((linMap hβ (contDiff_orbitLoop hγ₀) B hk o.T ((r, P), h)).1.2, (linMap hβ (contDiff_orbitLoop hγ₀) B hk o.T ((r, P), h)).2)

lemma linMap_eq_ifLin (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) :
    linMap hβ (contDiff_orbitLoop hγ₀) B hk o.T ((r, P), h) = ((r, (ifLin hγ₀ hβ B hk r P h).1), (ifLin hγ₀ hβ B hk r P h).2) := rfl

/-- The splicing projection at a periodic orbit. -/
def ifProj (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : (WeightedOrbit.sc o) 0 := linProj hβ (contDiff_orbitLoop hγ₀) B hk o.T (r, P) h

lemma parGl_ifLin (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) : parGl o.T (r, (ifLin hγ₀ hβ B hk r P h).1) = parGl o.T (r, P) :=
  coreGl_linMap hβ (contDiff_orbitLoop hγ₀) hk ((r, P), h)

variable {B} {ε : ℝ} (hε : PhaseRadius (contDiff_orbitLoop hγ₀) B (o.k : ℤ) ε)

include hε in
lemma ifLin_zero (P : W4) (h : (WeightedOrbit.sc o) 0) : ifLin hγ₀ hβ B hk 0 P h = (P, h) := by
  rw [ifLin, linMap_of_zero hβ (contDiff_orbitLoop hγ₀) hk hε]

variable {r : ℝ} (hr : 0 < r) {P : W4} {h : (WeightedOrbit.sc o) 0} (hx : ((r, P), h) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε)
include hε hr hx

/-- **The new lower map is the old one for `s ≤ R/2 - 1`.** -/
theorem ifX_ifLin {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P)) / 2 - 1) :
    ifX o γ₀ (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P h).2 p = ifX o γ₀ P h p := by
  have L := linSol (contDiff_orbitLoop hγ₀) hε hr hx
  have hR : 3 < glLength (parGl o.T (r, P)) / 2 := three_lt_half (L.ne o.T_pos) L.small
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  have hz : (upP p).1.1 ≤ glLength (coreGl o.T (r, P)) := by rw [e]; change _ ≤ glLength (parGl o.T (r, P)); linarith
  have h1 := valP_linVal hβ hk o.T_pos L (upP p)
  have h2 : β ((upP p).1.1 - glLength (coreGl o.T (r, P)) / 2) = 1 := hβ.one_of_le _ (by rw [e]; change p.1 - glLength (parGl o.T (r, P)) / 2 ≤ _; linarith)
  have h3 : β (-((upP p).1.1 - glLength (coreGl o.T (r, P)) / 2)) = 0 := hβ.zero_of_ge (by rw [e]; change _ ≤ -(p.1 - glLength (parGl o.T (r, P)) / 2); linarith)
  rw [dif_pos hz, h2, GWMemoir.Neck.F3_one, one_smul, glueVal, h2, h3, one_smul, zero_smul, add_zero] at h1
  rw [ifX_eq hγ₀ _ _ hp, ifX_eq hγ₀ _ _ hp]
  refine (congrArg₂ (· + ·) rfl h1).trans ?_
  change stdP o.T (orbitLoop hγ₀) o.k (linPar o.δ o.δ_pos.le o.δ_mono (coreGl o.T (r, P)) P (linD (contDiff_orbitLoop hγ₀) B o.k o.T ((r, P), h)) h) (upP p) + _ = _
  abel

/-- **The new upper map is the old one for `s' ≥ -(R/2 - 1)`.** -/
theorem ifY_ifLin {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P)) / 2 - 1) :
    ifY o γ₀ (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P h).2 p = ifY o γ₀ P h p := by
  have L := linSol (contDiff_orbitLoop hγ₀) hε hr hx
  have hR : 3 < glLength (parGl o.T (r, P)) / 2 := three_lt_half (L.ne o.T_pos) L.small
  have e : (dnP p).1.1 = -p.1 := congrArg Neg.neg (max_eq_left hp)
  have hz : -glLength (coreGl o.T (r, P)) ≤ (dnP p).1.1 := by rw [e]; change -glLength (parGl o.T (r, P)) ≤ _; linarith
  have h1 := valN_linVal hβ hk o.T_pos L (dnP p)
  have h2 : β (-(dnP p).1.1 - glLength (coreGl o.T (r, P)) / 2) = 1 := hβ.one_of_le _ (by rw [e]; change - -p.1 - glLength (parGl o.T (r, P)) / 2 ≤ _; linarith)
  have e3 : (upPt (glLength (coreGl o.T (r, P))) (glTwist (coreGl o.T (r, P)) : S¹) (dnP p) hz).1.1 = -p.1 + glLength (parGl o.T (r, P)) := by
    change (dnP p).1.1 + _ = _; rw [e]; rfl
  have h3 : β ((upPt (glLength (coreGl o.T (r, P))) (glTwist (coreGl o.T (r, P)) : S¹) (dnP p) hz).1.1 - glLength (coreGl o.T (r, P)) / 2) = 0 := hβ.zero_of_ge (by
    rw [e3]; change _ ≤ _ - glLength (parGl o.T (r, P)) / 2; linarith)
  have h4 : β (-((upPt (glLength (coreGl o.T (r, P))) (glTwist (coreGl o.T (r, P)) : S¹) (dnP p) hz).1.1 - glLength (coreGl o.T (r, P)) / 2)) = 1 := hβ.one_of_le _ (by
    rw [e3]; change -(_ - glLength (parGl o.T (r, P)) / 2) ≤ _; linarith)
  rw [dif_pos hz, h2, GWMemoir.Neck.F3_one, one_smul, glueVal, h3, h4, one_smul, zero_smul, zero_add, lowPt_upPt] at h1
  rw [ifY_eq hγ₀ _ _ hp, ifY_eq hγ₀ _ _ hp]
  refine (congrArg₂ (· + ·) rfl h1).trans ?_
  change stdN o.T (orbitLoop hγ₀) o.k (linPar o.δ o.δ_pos.le o.δ_mono (coreGl o.T (r, P)) P (linD (contDiff_orbitLoop hγ₀) B o.k o.T ((r, P), h)) h) (dnP p) + _ = _
  abel

/-- **The glued map does not change.** -/
theorem ifNeck_ifLin {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P))) :
    ifNeck β o γ₀ r (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P h).2 p = ifNeck β o γ₀ r P h p := by
  have hz : (upP p).1.1 ≤ glLength (coreGl o.T (r, P)) := (max_eq_left hp).le.trans hp'
  have ea := parGl_ifLin hγ₀ hβ B hk r P h
  have hp2 : p.1 ≤ glLength (parGl o.T (r, (ifLin hγ₀ hβ B hk r P h).1)) := by rwa [ea]
  have hz2 : (upP p).1.1 ≤ glLength (coreGl o.T (r, (ifLin hγ₀ hβ B hk r P h).1)) := (max_eq_left hp).le.trans hp2
  rw [ifNeck_eq_gluedMap hγ₀ hβ r P h hp hp' hz, ifNeck_eq_gluedMap hγ₀ hβ r _ _ hp hp2 hz2,
    ← gluedMap_linMap hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos hr hx (upP p) hz]
  have key : ∀ (a : ℂ) (_ : a = coreGl o.T (r, P)) (hz' : (upP p).1.1 ≤ glLength a), gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k a (ifLin hγ₀ hβ B hk r P h).1
      (ifLin hγ₀ hβ B hk r P h).2 (upP p) hz' = gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k (coreGl o.T (r, P)) (ifLin hγ₀ hβ B hk r P h).1
      (ifLin hγ₀ hβ B hk r P h).2 (upP p) hz := by
    rintro _ rfl _; rfl
  exact key _ ea hz2

/-- **The new element depends only on the glued map**, up to integers in the representatives of the angles. -/
theorem ifLin_congr {P₂ : W4} {h₂ : (WeightedOrbit.sc o) 0} (hx₂ : ((r, P₂), h₂) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε) (ea : parGl o.T (r, P₂) = parGl o.T (r, P))
    (e : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (parGl o.T (r, P)) → ifNeck β o γ₀ r P h p = ifNeck β o γ₀ r P₂ h₂ p) :
    RotPar o.k 0 0 (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P₂ h₂).1 ∧ (ifLin hγ₀ hβ B hk r P₂ h₂).2 = (ifLin hγ₀ hβ B hk r P h).2 :=
  linMap_congr_glued hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos hr hx hx₂ ea fun z hz => by
    obtain ⟨p, hp, rfl, hpz⟩ := exists_upP z
    have hp' : p.1 ≤ glLength (parGl o.T (r, P)) := hpz.le.trans hz
    have hz2 : (upP p).1.1 ≤ glLength (coreGl o.T (r, P₂)) := by change _ ≤ glLength (parGl o.T (r, P₂)); rw [ea]; exact hz
    rw [← ifNeck_eq_gluedMap hγ₀ hβ r P h hp hp' hz, e p hp hp', ifNeck_eq_gluedMap hγ₀ hβ r P₂ h₂ hp (by rwa [ea]) hz2]
    have key : ∀ (a : ℂ) (_ : a = coreGl o.T (r, P)) (hz' : (upP p).1.1 ≤ glLength a), gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k a P₂ h₂ (upP p) hz' =
        gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k (coreGl o.T (r, P)) P₂ h₂ (upP p) hz := by
      rintro _ rfl _; rfl
    exact key _ ea hz2

omit hr in
/-- **The fixed points are the splicing core.** -/
theorem ifLin_eq_self_iff (hr : 0 ≤ r) : ifLin hγ₀ hβ B hk r P h = (P, h) ↔ ifProj hγ₀ hβ B hk r P h = h := by
  rw [ifProj, ← linMap_eq_self_iff hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := ((r, P), h)) hr hx, linMap_eq_ifLin]
  exact ⟨fun h => by rw [h], fun h => Prod.ext (congrArg (fun x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 => (x.1 : ℝ × W4).2) h) (congrArg (fun x : (coreSc N o.δ o.δ_pos.le o.δ_mono) 0 => x.2) h)⟩

omit hr in
/-- **The image lies in the splicing core.** -/
theorem ifProj_ifLin (hr : 0 ≤ r) : ifProj hγ₀ hβ B hk r (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P h).2 = (ifLin hγ₀ hβ B hk r P h).2 :=
  linMap_proj hβ (contDiff_orbitLoop hγ₀) hk hε o.T_pos (x := ((r, P), h)) hr hx

omit hr hx hε in
include hγ₀ in
/-- Parameters which agree modulo integers give the same standard maps. -/
lemma ifX_ifY_congr {P P' : W4} {h h' : (WeightedOrbit.sc o) 0} (hP : RotPar o.k 0 0 P P') {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    (valP h' (upP p) = valP h (upP p) → ifX o γ₀ P' h' p = ifX o γ₀ P h p) ∧ (valN h' (dnP p) = valN h (dnP p) → ifY o γ₀ P' h' p = ifY o γ₀ P h p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  rw [smul_zero, add_zero] at h3
  rw [sub_zero, sub_zero] at h4
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [ifX_eq hγ₀ _ _ hp, ifX_eq hγ₀ _ _ hp, e]; simp only [stdP, h1, h3]
  · rw [ifY_eq hγ₀ _ _ hp, ifY_eq hγ₀ _ _ hp, e]; simp only [stdN, h2, h3, h4]

/-- **Two elements with the same glued map for `s₁ ≤ s ≤ R - s₁`** have images which agree for `s ≥ s₁`. -/
theorem ifLin_local {P₂ : W4} {h₂ : (WeightedOrbit.sc o) 0} (hx₂ : ((r, P₂), h₂) ∈ coreSmall N o.δ o.δ_pos.le o.δ_mono o.T ε) (ea : parGl o.T (r, P₂) = parGl o.T (r, P))
    {s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs : s₁ ≤ glLength (parGl o.T (r, P)) / 2 - 1)
    (e : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → p.1 ≤ glLength (parGl o.T (r, P)) - s₁ → ifNeck β o γ₀ r P h p = ifNeck β o γ₀ r P₂ h₂ p) :
    RotPar o.k 0 0 (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P₂ h₂).1 ∧ ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
      ifX o γ₀ (ifLin hγ₀ hβ B hk r P₂ h₂).1 (ifLin hγ₀ hβ B hk r P₂ h₂).2 p = ifX o γ₀ (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P h).2 p ∧
      ifY o γ₀ (ifLin hγ₀ hβ B hk r P₂ h₂).1 (ifLin hγ₀ hβ B hk r P₂ h₂).2 p = ifY o γ₀ (ifLin hγ₀ hβ B hk r P h).1 (ifLin hγ₀ hβ B hk r P h).2 p := by
  obtain ⟨h1, h2, h3⟩ := linMap_local hβ hk hε o.T_pos hr hx hx₂ ea hs fun z hz hz1 hz2 => by
    obtain ⟨p, hp, rfl, hpz⟩ := exists_upP z
    have hp' : p.1 ≤ glLength (parGl o.T (r, P)) := hpz.le.trans hz
    have hz' : (upP p).1.1 ≤ glLength (coreGl o.T (r, P₂)) := by change _ ≤ glLength (parGl o.T (r, P₂)); rw [ea]; exact hz
    rw [← ifNeck_eq_gluedMap hγ₀ hβ r P h hp hp' hz, e p (hz1.trans hpz.ge) (hpz.le.trans hz2), ifNeck_eq_gluedMap hγ₀ hβ r P₂ h₂ hp (by rwa [ea]) hz']
    have key : ∀ (a : ℂ) (_ : a = coreGl o.T (r, P)) (hz' : (upP p).1.1 ≤ glLength a), gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k a P₂ h₂ (upP p) hz' =
        gluedMap β o.T (expProfile r) (orbitLoop hγ₀) o.k (coreGl o.T (r, P)) P₂ h₂ (upP p) hz := by
      rintro _ rfl _; rfl
    exact key _ ea hz'
  refine ⟨h1, fun p hp => ?_⟩
  have hp0 := hs0.trans hp
  exact ⟨(ifX_ifY_congr hγ₀ h1 hp0).1 (h2 _ (hp.trans (max_eq_left hp0).ge)), (ifX_ifY_congr hγ₀ h1 hp0).2 (h3 _ (neg_le_neg (hp.trans (max_eq_left hp0).ge)))⟩

omit hr hx hε in
/-- **The property `π h = h` depends only on `h` for `s ≥ s₁`.** -/
theorem ifProj_local (hr : 0 ≤ r) (hP : (r, P) ∈ corePar o.T) {s₁ : ℝ} (hs : r ≠ 0 → s₁ ≤ glLength (parGl o.T (r, P)) / 2 - 1) (h1 : ifProj hγ₀ hβ B hk r P h = h)
    {h₂ : (WeightedOrbit.sc o) 0} (e : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ifX o γ₀ P h₂ p = ifX o γ₀ P h p ∧ ifY o γ₀ P h₂ p = ifY o γ₀ P h p) : ifProj hγ₀ hβ B hk r P h₂ = h₂ := by
  refine linProj_local hβ hk o.T_pos hr hP hs h1 (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨p, hp, rfl, hpz⟩ := exists_upP z
    exact add_left_cancel (e p (hz.trans hpz.ge)).1
  · obtain ⟨p, hp, rfl, hpz⟩ := exists_dnP z
    exact add_left_cancel (e p (by linarith)).2

end Iface

/-! ## 2. At a node -/

section Node

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (N) in
/-- The data of the splicing at a node: the asymptotic constants are all vectors. -/
def ndNeck : NeckData ℂ (Option (Fin N)) (Option (Fin N)) :=
  Node.neck (J := fun _ => 0) contDiff_const (b := fun _ => 0) contDiff_const (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 4)) (a := id) contDiff_id.contDiffOn fun _ h => mem_ball_zero_iff.1 h

/-- The splicing projection at a node. -/
def ndProj (a : ℂ) : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) :=
  (swapSc N δ h0 hmono).comp (((ndNeck N).projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ a).comp (unswapSc N δ h0 hmono))

/-- **The element of the splicing core with the same glued map**, `(b + λ_a(h), π_a h)`. -/
def ndLin (a : ℂ) (x : (nvSc N δ h0 hmono) 0) : (nvSc N δ h0 hmono) 0 := ((nodeCo hβ a x).1, ndProj hβ a 0 x.2)

lemma ndProj_zero (h : (orbitSc N δ h0 hmono) 0) : ndProj hβ 0 0 h = h :=
  congrArg (swapSc N δ h0 hmono 0) ((ndNeck N).projOp_of_zero (ℓ := 3) (by norm_num) hβ (p := (0 : ℂ)) rfl 0 _)

lemma ndLin_zero (x : (nvSc N δ h0 hmono) 0) : ndLin hβ 0 x = x := by rw [ndLin, nodeCo_zero, ndProj_zero]

variable {a : ℂ} (h0a : a ≠ 0) (ha : ‖a‖ < 1 / 4) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0)

variable (a) in
/-- The mean over the middle loop. -/
abbrev ndLam : Option (Fin N) → ℝ := (ndNeck N).lam (ℓ := 3) (by norm_num) δ h0 hmono a 0 (unswapSc N δ h0 hmono 0 h)

include h0a ha in
theorem crd_nodeCo_fst (i : Option (Fin N)) : crd i (nodeCo hβ a (b, h)).1 = crd i b + ndLam a h i := by
  have hR := three_lt_half h0a ha
  have h1 : ndLam a h i = ∫ t in (0 : ℝ)..1, crd i (midVal h0a ha h (t : S¹)) := by
    refine (lam_mid (ndNeck N) (p := a) h0a ha (fun _ _ _ => rfl) h i).trans (intervalIntegral.integral_congr fun t _ => ?_)
    change ∑ j, (1 : Matrix (Option (Fin N)) (Option (Fin N)) ℝ) i j * crd j (midVal h0a ha h (t : S¹)) = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_mul]) fun h => absurd (Finset.mem_univ _) h, Matrix.one_apply_eq, one_mul]
  have h2 : crd i (nodeCo hβ a (b, h)).1 = midMean (by norm_num) hβ (nodeW hβ a (b, h)) i := congrFun (congrArg Prod.fst (nodeCo_eq hβ h0a ha (b, h))) i
  rw [h2, finMean_eq _ hβ h0a (ha.trans_le quarter_le_three), h1]
  have h3 : ∀ t : ℝ, fnZ (by norm_num) (nodeW hβ a (b, h)) (⟨glLength a / 2, by constructor <;> linarith⟩, (t : S¹)) i = crd i b + crd i (midVal h0a ha h (t : S¹)) := fun t => by
    refine (fnZ_nodeW hβ h0a ha b h (p := (glLength a / 2, t)) (by simp only; linarith) (by simp only; linarith) i).trans ?_
    rw [nodeZ_eq hβ, crd_add, midVal_eq_glueVal hβ h0a ha h]
    refine congrArg (crd i b + crd i ·) ?_
    have e1 : upP (glLength a / 2, t) = midP (glLength_nonneg' h0a ha) (t : S¹) := Prod.ext (clampP_of_nonneg (by simp only; linarith)) rfl
    have hz : (upP (glLength a / 2, t)).1.1 ≤ glLength a := by rw [e1]; exact midP_le _ _
    have e2 : lowPt (glLength a) (glTwist a : S¹) (upP (glLength a / 2, t)) hz = dnP (glLength a - glLength a / 2, glTwist a - t) :=
      lowPt_upP (p := (glLength a / 2, t)) (by simp only; linarith) (by simp only; linarith) hz
    rw [← e2]
    simp only [glueVal, e1]; rfl
  simp only [h3]
  have hc : Continuous fun t : ℝ => crd i (midVal h0a ha h (t : S¹)) := ((continuous_apply i).comp (crdE N).continuous : Continuous fun v : Tgt N => crd i v).comp ((continuous_midVal h0a ha h).comp continuous_coeCircle)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _)]
  simp

lemma sum_ndLam (i : Option (Fin N)) (t : ℝ) : ∑ j, ndLam a h j * (ndNeck N).Xx.B i j (a, t) = ndLam a h i := by
  change ∑ j, ndLam a h j * (1 : Matrix (Option (Fin N)) (Option (Fin N)) ℝ) i j = _
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, mul_zero]) fun h => absurd (Finset.mem_univ _) h, Matrix.one_apply_eq, mul_one]

include h0a ha in
/-- **The values of `π_a h` on `ℝ⁺ × S¹`.** -/
theorem valP_ndProj (z : HalfP) (hz : z.1.1 ≤ glLength a) : valP (ndProj hβ a 0 h) z = F3 (β (z.1.1 - glLength a / 2)) • (b + glueVal β a h z hz - (nodeCo hβ a (b, h)).1) := by
  refine crd_ext fun i => ?_
  obtain ⟨t, ht⟩ := coeCircle_surj z.2
  refine (valP_projOp (ndNeck N) hβ (p := a) h0a ha h z ht.symm i).trans ?_
  rw [dif_pos (show z.1.1 ≤ glLength ((ndNeck N).a a) from hz), sum_ndLam, crd_smul, crd_sub, crd_add, crd_nodeCo_fst hβ h0a ha]
  change F3 (β (z.1.1 - glLength a / 2)) * (crd i (glueVal β a h z hz) - _) = _
  ring

include h0a ha in
/-- **The values of `π_a h` on `ℝ⁻ × S¹`.** -/
theorem valN_ndProj (z : HalfN) (hz : -glLength a ≤ z.1.1) : valN (ndProj hβ a 0 h) z =
    F3 (β (-z.1.1 - glLength a / 2)) • (b + glueVal β a h (upPt (glLength a) (glTwist a : S¹) z hz) (upPt_le hz) - (nodeCo hβ a (b, h)).1) := by
  refine crd_ext fun i => ?_
  obtain ⟨t, ht⟩ := coeCircle_surj z.2
  refine (valN_projOp (ndNeck N) hβ (p := a) h0a ha h z ht.symm i).trans ?_
  rw [dif_pos (show -glLength ((ndNeck N).a a) ≤ z.1.1 from hz)]
  rw [show ∑ j, (ndNeck N).lam (ℓ := 3) (by norm_num) δ h0 hmono a 0 (unswapSc N δ h0 hmono 0 h) j * (ndNeck N).Xy.B i j (a, t) = ndLam a h i from sum_ndLam h i t,
    crd_smul, crd_sub, crd_add, crd_nodeCo_fst hβ h0a ha]
  change F3 (β (-z.1.1 - glLength a / 2)) * (crd i (glueVal β a h (upPt (glLength a) (glTwist a : S¹) z hz) (upPt_le hz)) - _) = _
  ring

omit b in
include h0a ha in
lemma valP_ndProj_far (z : HalfP) (hz : ¬ z.1.1 ≤ glLength a) : valP (ndProj hβ a 0 h) z = 0 := by
  refine crd_ext fun i => ?_
  obtain ⟨t, ht⟩ := coeCircle_surj z.2
  refine (valP_projOp (ndNeck N) hβ (p := a) h0a ha h z ht.symm i).trans ?_
  rw [dif_neg (show ¬ z.1.1 ≤ glLength ((ndNeck N).a a) from hz), crd_zero]

omit b in
include h0a ha in
lemma valN_ndProj_far (z : HalfN) (hz : ¬ -glLength a ≤ z.1.1) : valN (ndProj hβ a 0 h) z = 0 := by
  refine crd_ext fun i => ?_
  obtain ⟨t, ht⟩ := coeCircle_surj z.2
  refine (valN_projOp (ndNeck N) hβ (p := a) h0a ha h z ht.symm i).trans ?_
  rw [dif_neg (show ¬ -glLength ((ndNeck N).a a) ≤ z.1.1 from hz), crd_zero]

include h0a ha in
/-- **The new lower map is the old one for `s ≤ R/2 - 1`.** -/
theorem nodeX_ndLin {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a / 2 - 1) : nodeX (ndLin hβ a (b, h)).1 (ndLin hβ a (b, h)).2 p = nodeX b h p := by
  have hR := three_lt_half h0a ha
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  have hz : (upP p).1.1 ≤ glLength a := by rw [e]; linarith
  have h1 := valP_ndProj hβ h0a ha b h (upP p) hz
  rw [hβ.one_of_le _ (by rw [e]; linarith), GWMemoir.Neck.F3_one, one_smul, glueVal, hβ.one_of_le _ (by rw [e]; linarith), hβ.zero_of_ge (by rw [e]; linarith), one_smul, zero_smul,
    add_zero] at h1
  rw [nodeX, nodeX]
  change (nodeCo hβ a (b, h)).1 + valP (ndProj hβ a 0 h) (upP p) = _
  rw [h1, add_sub_cancel]

include h0a ha in
/-- **The new upper map is the old one for `s' ≥ -(R/2 - 1)`.** -/
theorem nodeY_ndLin {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a / 2 - 1) : nodeY (ndLin hβ a (b, h)).1 (ndLin hβ a (b, h)).2 p = nodeY b h p := by
  have hR := three_lt_half h0a ha
  have e : (dnP p).1.1 = -p.1 := congrArg Neg.neg (max_eq_left hp)
  have hz : -glLength a ≤ (dnP p).1.1 := by rw [e]; linarith
  have h1 := valN_ndProj hβ h0a ha b h (dnP p) hz
  have e3 : (upPt (glLength a) (glTwist a : S¹) (dnP p) hz).1.1 = -p.1 + glLength a := by change (dnP p).1.1 + _ = _; rw [e]
  rw [hβ.one_of_le _ (by rw [e]; linarith), GWMemoir.Neck.F3_one, one_smul, glueVal, hβ.zero_of_ge (by rw [e3]; linarith), hβ.one_of_le _ (by rw [e3]; linarith), one_smul, zero_smul,
    zero_add, lowPt_upPt] at h1
  rw [nodeY, nodeY]
  change (nodeCo hβ a (b, h)).1 + valN (ndProj hβ a 0 h) (dnP p) = _
  rw [h1, add_sub_cancel]

include hβ in
/-- The glued map in terms of `glueVal`. -/
lemma nodeZ_eq_glueVal {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a) (hz : (upP p).1.1 ≤ glLength a) : nodeZ β a b h p = b + glueVal β a h (upP p) hz := by
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  rw [nodeZ_eq hβ, glueVal, lowPt_upP hp hp' hz, e]

include h0a ha in
/-- **The glued map does not change.** -/
theorem nodeZ_ndLin {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength a) : nodeZ β a (ndLin hβ a (b, h)).1 (ndLin hβ a (b, h)).2 p = nodeZ β a b h p := by
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  have hz : (upP p).1.1 ≤ glLength a := e.le.trans hp'
  have h1 : -glLength a ≤ (lowPt (glLength a) (glTwist a : S¹) (upP p) hz).1.1 := by
    have h2 : (0 : ℝ) ≤ (upP p).1.1 := (upP p).1.2
    change -glLength a ≤ (upP p).1.1 - glLength a
    linarith
  rw [nodeZ_eq_glueVal hβ _ _ hp hp' hz, nodeZ_eq_glueVal hβ _ _ hp hp' hz]
  change (nodeCo hβ a (b, h)).1 + glueVal β a (ndProj hβ a 0 h) (upP p) hz = _
  have h4 := valN_ndProj hβ h0a ha b h _ h1
  simp only [upPt_lowPt hz h1] at h4
  rw [glueVal, valP_ndProj hβ h0a ha b h _ hz, h4]
  set V := b + glueVal β a h (upP p) hz - (nodeCo hβ a (b, h)).1 with hV
  have e1 : -(lowPt (glLength a) (glTwist a : S¹) (upP p) hz).1.1 - glLength a / 2 = -((upP p).1.1 - glLength a / 2) := by
    change -((upP p).1.1 - glLength a) - glLength a / 2 = _
    ring
  rw [e1, smul_smul, smul_smul, ← add_smul, beta_F3_add hβ, one_smul, hV, add_sub_cancel]

include h0a ha in
/-- **The new element depends only on the glued map.** -/
theorem ndLin_congr {b' : Tgt N} {h' : (orbitSc N δ h0 hmono) 0} (e : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength a → nodeZ β a b h p = nodeZ β a b' h' p) :
    ndLin hβ a (b, h) = ndLin hβ a (b', h') := by
  have h1 := congrArg Prod.fst (nodeCo_congr hβ h0a ha b h e)
  have hv : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), b + glueVal β a h z hz = b' + glueVal β a h' z hz := fun z hz => by
    obtain ⟨p, hp, rfl, hpz⟩ := exists_upP z
    have hp' := hpz.le.trans hz
    rw [← nodeZ_eq_glueVal hβ b h hp hp' hz, ← nodeZ_eq_glueVal hβ b' h' hp hp' hz, e p hp hp']
  refine Prod.ext h1 (val_ext (funext fun z => ?_) (funext fun z => ?_))
  · by_cases hz : z.1.1 ≤ glLength a
    · refine (valP_ndProj hβ h0a ha b h z hz).trans (Eq.trans ?_ (valP_ndProj hβ h0a ha b' h' z hz).symm)
      rw [hv z hz, h1]
    · exact (valP_ndProj_far hβ h0a ha h z hz).trans (valP_ndProj_far hβ h0a ha h' z hz).symm
  · by_cases hz : -glLength a ≤ z.1.1
    · refine (valN_ndProj hβ h0a ha b h z hz).trans (Eq.trans ?_ (valN_ndProj hβ h0a ha b' h' z hz).symm)
      rw [hv, h1]
    · exact (valN_ndProj_far hβ h0a ha h z hz).trans (valN_ndProj_far hβ h0a ha h' z hz).symm

omit b in
include ha in
lemma mem_ndNeck : a ∈ (ndNeck N).D ∩ (ndNeck N).C := ⟨mem_ball_zero_iff.2 ha, mem_univ _⟩

include ha in
/-- **The fixed points are the splicing core.** -/
theorem ndLin_eq_self_iff : ndLin hβ a (b, h) = (b, h) ↔ ndProj hβ a 0 h = h := by
  refine ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext ?_ e⟩
  rcases eq_or_ne a 0 with rfl | h0a
  · rw [ndLin_zero]
  · have e1 : (ndNeck N).projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ a 0 (unswapSc N δ h0 hmono 0 h) = unswapSc N δ h0 hmono 0 h := congrArg (unswapSc N δ h0 hmono 0) e
    have e2 : ndLam a h = 0 := (((ndNeck N).projOp_eq_self_iff (by norm_num) hβ (mem_ndNeck ha) h0a 0 _).1 e1).2
    refine crd_ext fun i => ?_
    change crd i (nodeCo hβ a (b, h)).1 = crd i b
    rw [crd_nodeCo_fst hβ h0a ha, e2, Pi.zero_apply, add_zero]

include ha in
/-- **The image lies in the splicing core.** -/
theorem ndProj_idem : ndProj hβ a 0 (ndProj hβ a 0 h) = ndProj hβ a 0 h :=
  congrArg (swapSc N δ h0 hmono 0) ((ndNeck N).projOp_idem (ℓ := 3) (by norm_num) hβ (mem_ndNeck ha) 0 (unswapSc N δ h0 hmono 0 h))

include h0a ha in
/-- The mean of the glued map over the middle loop. -/
theorem crd_nodeCo_eq_mean (i : Option (Fin N)) : crd i (nodeCo hβ a (b, h)).1 = ∫ t in (0 : ℝ)..1, crd i (nodeZ β a b h (glLength a / 2, t)) := by
  have hR := three_lt_half h0a ha
  have h2 : crd i (nodeCo hβ a (b, h)).1 = midMean (by norm_num) hβ (nodeW hβ a (b, h)) i := congrFun (congrArg Prod.fst (nodeCo_eq hβ h0a ha (b, h))) i
  rw [h2, finMean_eq _ hβ h0a (ha.trans_le quarter_le_three)]
  exact intervalIntegral.integral_congr fun t _ => fnZ_nodeW hβ h0a ha b h (p := (glLength a / 2, t)) (by simp only; linarith) (by simp only; linarith) i

include h0a ha in
/-- **Two elements with the same glued map for `s₁ ≤ s ≤ R - s₁`** have images with the same value at the node, which agree for `s ≥ s₁`. -/
theorem ndLin_local {b' : Tgt N} {h' : (orbitSc N δ h0 hmono) 0} {s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs : s₁ ≤ glLength a / 2 - 1)
    (e : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → p.1 ≤ glLength a - s₁ → nodeZ β a b h p = nodeZ β a b' h' p) : (ndLin hβ a (b', h')).1 = (ndLin hβ a (b, h)).1 ∧ ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
      nodeX (ndLin hβ a (b', h')).1 (ndLin hβ a (b', h')).2 p = nodeX (ndLin hβ a (b, h)).1 (ndLin hβ a (b, h)).2 p ∧
      nodeY (ndLin hβ a (b', h')).1 (ndLin hβ a (b', h')).2 p = nodeY (ndLin hβ a (b, h)).1 (ndLin hβ a (b, h)).2 p := by
  have h1 : (nodeCo hβ a (b', h')).1 = (nodeCo hβ a (b, h)).1 := crd_ext fun i => by
    rw [crd_nodeCo_eq_mean hβ h0a ha, crd_nodeCo_eq_mean hβ h0a ha]
    exact intervalIntegral.integral_congr fun t _ => congrArg (crd i) (e (glLength a / 2, t) (by simp only; linarith) (by simp only; linarith)).symm
  have hv : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), s₁ ≤ z.1.1 → z.1.1 ≤ glLength a - s₁ → b + glueVal β a h z hz = b' + glueVal β a h' z hz := fun z hz h3 h4 => by
    obtain ⟨p, hp, rfl, hpz⟩ := exists_upP z
    have hp' := hpz.le.trans hz
    rw [← nodeZ_eq_glueVal hβ b h hp hp' hz, ← nodeZ_eq_glueVal hβ b' h' hp hp' hz, e p (h3.trans hpz.ge) (hpz.le.trans h4)]
  refine ⟨h1, fun p hp => ?_⟩
  have hp0 := hs0.trans hp
  have eu : (upP p).1.1 = p.1 := max_eq_left hp0
  have ed : (dnP p).1.1 = -p.1 := congrArg Neg.neg (max_eq_left hp0)
  constructor
  · refine congrArg₂ (· + ·) h1 ?_
    by_cases hz : (upP p).1.1 ≤ glLength a
    · refine (valP_ndProj hβ h0a ha b' h' _ hz).trans (Eq.trans ?_ (valP_ndProj hβ h0a ha b h _ hz).symm)
      rcases le_total p.1 (glLength a - s₁) with h2 | h2
      · rw [hv _ hz (hp.trans eu.ge) (eu.le.trans h2), h1]
      · rw [F3_high hβ (by rw [eu]; linarith), zero_smul, zero_smul]
    · exact (valP_ndProj_far hβ h0a ha h' _ hz).trans (valP_ndProj_far hβ h0a ha h _ hz).symm
  · refine congrArg₂ (· + ·) h1 ?_
    by_cases hz : -glLength a ≤ (dnP p).1.1
    · refine (valN_ndProj hβ h0a ha b' h' _ hz).trans (Eq.trans ?_ (valN_ndProj hβ h0a ha b h _ hz).symm)
      have e3 : (upPt (glLength a) (glTwist a : S¹) (dnP p) hz).1.1 = -p.1 + glLength a := by change (dnP p).1.1 + _ = _; rw [ed]
      rcases le_total p.1 (glLength a - s₁) with h2 | h2
      · rw [hv _ (upPt_le hz) (by rw [e3]; linarith) (by rw [e3]; linarith), h1]
      · rw [F3_high hβ (by rw [ed]; linarith), zero_smul, zero_smul]
    · exact (valN_ndProj_far hβ h0a ha h' _ hz).trans (valN_ndProj_far hβ h0a ha h _ hz).symm

omit b in
include ha in
/-- **The property `π_a h = h` depends only on `h` for `s ≥ s₁`.** -/
theorem ndProj_local {h' : (orbitSc N δ h0 hmono) 0} {s₁ : ℝ} (hs0 : 0 ≤ s₁) (hs : a ≠ 0 → s₁ ≤ glLength a / 2 - 1) (h1 : ndProj hβ a 0 h = h)
    (e : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → valP h' (upP p) = valP h (upP p) ∧ valN h' (dnP p) = valN h (dnP p)) : ndProj hβ a 0 h' = h' := by
  rcases eq_or_ne a 0 with rfl | h0a
  · exact ndProj_zero hβ h'
  replace hs := hs h0a
  have hR := three_lt_half h0a ha
  have h2 := (ndLin_eq_self_iff hβ ha 0 h).2 h1
  have h3 := ndLin_local hβ h0a ha (b := 0) (h := h) (b' := 0) (h' := h') hs0 hs fun p hp hp' => by
    simp only [nodeZ, nodeX, nodeY]
    rw [(e p hp).1, (e (glLength a - p.1, glTwist a - p.2) (by simp only; linarith)).2]
  have h4 : (ndLin hβ a ((0 : Tgt N), h')).1 = 0 := h3.1.trans (congrArg Prod.fst h2)
  have h5 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → nodeX (ndLin hβ a ((0 : Tgt N), h')).1 (ndLin hβ a ((0 : Tgt N), h')).2 p = nodeX 0 h' p ∧
      nodeY (ndLin hβ a ((0 : Tgt N), h')).1 (ndLin hβ a ((0 : Tgt N), h')).2 p = nodeY 0 h' p := fun p hp => by
    rcases le_total s₁ p.1 with h6 | h6
    · refine ⟨(h3.2 p h6).1.trans ?_, (h3.2 p h6).2.trans ?_⟩
      · rw [h2, nodeX, nodeX, (e p h6).1]
      · rw [h2, nodeY, nodeY, (e p h6).2]
    · exact ⟨nodeX_ndLin hβ h0a ha 0 h' hp (h6.trans hs), nodeY_ndLin hβ h0a ha 0 h' hp (h6.trans hs)⟩
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP z
    have := (h5 p hp).1
    rw [h4] at this
    exact add_left_cancel this
  · obtain ⟨p, hp, rfl, -⟩ := exists_dnP z
    have := (h5 p hp).2
    rw [h4] at this
    exact add_left_cancel this

omit h in
/-- `(a, b, h) ↦ (b + λ_a(h), π_a h)` is sc-smooth for `|a| < 1/4`, `a = 0` included. -/
theorem isScSmooth_ndLin (hδ : 0 < δ 0) {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {a : E 0 → ℂ} {f : E 0 → (nvSc N δ h0 hmono) 0}
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (hf : IsScSmooth U f) (h : ∀ x ∈ U, ‖a x‖ < 1 / 4) : IsScSmooth U fun x => ndLin hβ (a x) (f x) := by
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (Tgt N)) (orbitSc N δ h0 hmono)).isScSmooth (isScDomain_univ _)) (isScSmooth_nodeCo hβ hδ hU ha hf h) (mapsTo_univ _ _)
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc (ScBanach.const (Tgt N)) (orbitSc N δ h0 hmono)).isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)
  exact h1.scPair hU (isScSmooth_family_comp hU (ndNeck N).isOpen_D (fun n => ((ndNeck N).isScFam_projOp (by norm_num) hβ hδ n).sandwich (swapSc N δ h0 hmono) (unswapSc N δ h0 hmono)) ha h2
    fun x hx => mem_ball_zero_iff.2 (h x hx))

end Node

end SFT.Filler
