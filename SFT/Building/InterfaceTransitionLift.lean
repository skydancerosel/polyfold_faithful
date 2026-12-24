import SFT.Building.InterfaceTransitionPair
import SFT.Orbit.OrbitPolyfold

/-!
# The transition at one interface: the lift and the retraction

Blueprint for the stable buildings, 12.2, for the pairs of disks `D`, `D'` and a weighted periodic orbit `o`; J. W. Fish, H. Hofer, *Polyfold
Constructions*, Theorem 3.20 and Definition 3.29.  An element `(r, u)`, `u = Ξ(c^x, c^y, m, ϑ) + h`, over `D` is given.  Near the orbit the new element over
`D'` is `(-d₋) ∗ (⊕̄(r, u) ∘ φ⁻¹)` with `φ⁻¹` as in `SFT.endMap`.

* `upP`, `dnP`, `neckPt`: the points of the half cylinders and of the glued cylinder `Z_a`, for `(s, t) ∈ ℝ × ℝ`; `gluedFun_neckPt`.
* `TransData`: sc-smooth functions `r`, `P = (c^x, c^y, m, ϑ)`, `h`, `θ`, `d₋`, `d₊`, and `A^x`, `A^y`, `U`; `TransData.r'`, `.P'`, `.a`, `.a'`: the new
  parameters and the gluing parameters; `TransData.SmoothAt`.
* **`IsTransition`**: an element `y'` of `Y_{D'}` is the transformed element: on the necks it is given by the formula above, and on collars of the
  boundary circles of the disks its remainder is a function `g`.
* **`exists_interfaceLift`**: the lift `(r', Ξ(c̃^x, c̃^y, m̃, ϑ̃) + h')` is sc-smooth, and the transformed element is `⊕̄'` of the lift.
* **`interface_transition`**: the transformed element is an sc-smooth function with values in `Y_{D'}`, and so is its image `K(y') ∈ 𝒱'`.

## What to compare with the blueprint

The formula `E = [T Re U, γ₀(…) - γ₀(…)] + ⊕_a(h) ∘ φ⁻¹` of 12.2 is used for `s̃ ≥ T₁` only, since `φ⁻¹` has the normal form of 5.2 only near the
node.  On the collars the remainder `g` is a datum: it comes from the sc-smoothness of the transition away from the nodes.  The angle `ϑ` is a real
sc-smooth function, a lift of `[x̂, ŷ]`.  All weights satisfy `δ_m < 2π` (Definition 18.21).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.General GWMemoir.Comp51

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Points of the necks -/

section Points

/-- The point `(s, t)` of `ℝ⁺ × S¹`. -/
def upP (p : ℝ × ℝ) : HalfP := (clampP p.1, (p.2 : S1))

/-- The point `(-s, -t)` of `ℝ⁻ × S¹`. -/
def dnP (p : ℝ × ℝ) : HalfN := (clampN p.1, ((-p.2 : ℝ) : S1))

lemma exists_upP (z : HalfP) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ upP p = z ∧ p.1 = z.1.1 := by
  obtain ⟨⟨s, hs⟩, x⟩ := z
  obtain ⟨t, rfl⟩ := coeCircle_surj x
  exact ⟨(s, t), hs, Prod.ext (clampP_of_nonneg hs) rfl, rfl⟩

lemma exists_dnP (z : HalfN) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ dnP p = z ∧ p.1 = -z.1.1 := by
  obtain ⟨⟨s, hs⟩, x⟩ := z
  obtain ⟨t, rfl⟩ := coeCircle_surj x
  have hs' : 0 ≤ -s := neg_nonneg.2 hs
  refine ⟨(-s, -t), hs', Prod.ext ?_ ?_, rfl⟩
  · exact (clampN_of_nonneg hs').trans (Subtype.ext (neg_neg s))
  · simp only [dnP, neg_neg]

variable {D : DiskPair}

/-- The point of `Z_a` with the coordinates `(s, t)` in the lower disk. -/
def neckPt (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : ℂ) (p : ℝ × ℝ) : D.X.Pt × D.Y.Pt :=
  twoPt x₀ y₀ (upP p) (dnP (glLength a - p.1, glTwist a - p.2))

/-- The points of `Z_a` are the points `neckPt a (s, t)`, `0 ≤ s ≤ R`. -/
lemma twoPt_eq_neckPt (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {a α : ℂ} {R : ℝ} {p : ℝ × ℝ} (h0 : 0 ≤ p.1) (h : (upP p).1.1 ≤ R) (hR : R = glLength a)
    (hα : α = a) : twoPt x₀ y₀ (upP p) (lowPt R (glTwist α : S1) (upP p) h) = neckPt x₀ y₀ a p := by
  subst hα hR
  have e : (upP p).1.1 = p.1 := max_eq_left h0
  rw [neckPt]
  congr 1
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (upP p).1.1 - glLength α = -max (glLength α - p.1) 0
    rw [max_eq_left (by rw [← e]; linarith), e]; ring
  · change (p.2 : S1) - (glTwist α : S1) = ((-(glTwist α - p.2) : ℝ) : S1)
    rw [← AddCircle.coe_sub]; congr 1; ring

end Points

/-! ## 2. The glued map in these coordinates -/

section Values

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ}

section
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma edge_zero {s : ℝ} (h : s ≤ 0) : edge s = 0 := Real.smoothTransition.zero_of_nonpos h

lemma edge_one {s : ℝ} (h : 1 ≤ s) : edge s = 1 := Real.smoothTransition.one_of_one_le h

lemma cylX_eq (h : (orbitSc N δ h0 hmono) 0) {p : ℝ × ℝ} (hp : 1 ≤ p.1) : cylX h p = valP h (upP p) := by
  rw [cylX, edge_one hp, one_smul]; rfl

lemma cylY_eq (h : (orbitSc N δ h0 hmono) 0) {p : ℝ × ℝ} (hp : 1 ≤ p.1) : cylY h p = valN h (dnP p) := by
  rw [cylY, edge_one hp, one_smul]; rfl

end

/-- The parametrization `γ₀` as a periodic function on `ℝ`. -/
def loopR (γ₀ : S1 → RN N) (t : ℝ) : RN N := γ₀ (t : S1)

lemma loopR_per (γ₀ : S1 → RN N) (t : ℝ) : loopR γ₀ (t + 1) = loopR γ₀ t := by rw [loopR, loopR, AddCircle.coe_add_period]

lemma nsmul_coe (k : ℕ) (t : ℝ) : k • (t : S1) = ((k * t : ℝ) : S1) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma orbQ_eq (c m : ℝ) (p : ℝ × ℝ) : orbQ o γ₀ c (m : S1) p.1 (p.2 : S1) = stdEnd (loopR γ₀) o.T o.k c m p := by
  refine Prod.ext rfl ?_
  simp only [orbQ, stdEnd, loopR, nsmul_coe, ← AddCircle.coe_add, Int.cast_natCast]

lemma zdLift_up (p : (zdSc o) 0) {q : ℝ × ℝ} (hq : 0 ≤ q.1) : (zdLift hγ₀ x₀ y₀ p).1.1 (sigmaP x₀ (upP q)) =
    stdEnd (loopR γ₀) o.T o.k p.1.1 p.1.2.2.1 q + valP p.2 (upP q) := by
  rw [zdLift_fst, ← orbQ_eq]
  have e : ((upP q).1 : ℝ) = q.1 := max_eq_left hq
  rw [e]; rfl

lemma zdLift_dn (p : (zdSc o) 0) {q : ℝ × ℝ} (hq : 0 ≤ q.1) : (zdLift hγ₀ x₀ y₀ p).1.2.2 (sigmaN y₀ (dnP q)) =
    stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) p.1.2.1 (p.1.2.2.1 + o.k * p.1.2.2.2) q + valN p.2 (dnP q) := by
  rw [zdLift_snd]
  have e : ((dnP q).1 : ℝ) = -q.1 := congrArg Neg.neg (max_eq_left hq)
  rw [e]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [stdEnd]; ring
  · simp only [stdEnd, loopR, dnP, nsmul_coe, ← AddCircle.coe_add]
    congr 2; push_cast; ring

variable {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0} (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o)

include h in
lemma glLength_parGl : expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs = glLength (parGl o.T ((r : ℝ), p.1)) := by
  rw [← glLength_coord x₀ y₀, coord_aBar_zdLift hγ₀ x₀ y₀ h.1]; rfl

include h in
/-- **The glued map** at the point with the coordinates `(s, t)`, `0 ≤ s ≤ R`. -/
theorem gluedFun_neckPt (hβ : IsCutoff β) {a : ℂ} (ha : a = parGl o.T ((r : ℝ), p.1)) {q : ℝ × ℝ} (h0 : 0 ≤ q.1) (h1 : q.1 ≤ glLength a) :
    gluedFun β (r, zdLift hγ₀ x₀ y₀ p) (neckPt x₀ y₀ a q) = stdEnd (loopR γ₀) o.T o.k p.1.1 p.1.2.2.1 q +
      (β (q.1 - glLength a / 2) • valP p.2 (upP q) +
        β (-(q.1 - glLength a / 2)) • valN p.2 (dnP (glLength a - q.1, glTwist a - q.2))) := by
  have eR := (glLength_parGl hγ₀ x₀ y₀ h).trans (congrArg glLength ha.symm)
  have eC : GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p)) = a := (coord_aBar_zdLift hγ₀ x₀ y₀ h.1).trans ha.symm
  have e : ((upP q).1 : ℝ) = q.1 := max_eq_left h0
  have hz : (upP q).1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ p)).abs := by rw [e, eR]; exact h1
  have key := gluedFun_twoPt (β := β) hγ₀ x₀ y₀ h (upP q) hz
  rw [twoPt_eq_neckPt x₀ y₀ h0 hz eR eC] at key
  have e2 : ∀ (R : ℝ) (α : ℂ) (hR : (upP q).1.1 ≤ R), R = glLength a → α = a →
      lowPt R (glTwist α : S1) (upP q) hR = dnP (glLength a - q.1, glTwist a - q.2) := by
    rintro R α hR rfl rfl
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (upP q).1.1 - glLength α = -max (glLength α - q.1) 0
      rw [max_eq_left (by linarith), e]; ring
    · change (q.2 : S1) - (glTwist α : S1) = ((-(glTwist α - q.2) : ℝ) : S1)
      rw [← AddCircle.coe_sub]; congr 1; ring
  rw [e2 _ _ hz eR eC] at key
  rw [key, eR, e]
  have e3 : orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) q.1 (upP q).2 = stdEnd (loopR γ₀) o.T o.k p.1.1 p.1.2.2.1 q := orbQ_eq _ _ _
  rw [e3]
  have hs := hβ.symm (q.1 - glLength a / 2)
  generalize stdEnd (loopR γ₀) o.T o.k p.1.1 p.1.2.2.1 q = v
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, add_comm (β _), hs, one_smul]

include h in
/-- The glued map is `neckVal` for `1 ≤ s ≤ R - 1`. -/
theorem gluedFun_eq_neckVal (hβ : IsCutoff β) {a : ℂ} (ha : a = parGl o.T ((r : ℝ), p.1)) {q : ℝ × ℝ} (h0 : 1 ≤ q.1) (h1 : q.1 ≤ glLength a - 1) :
    gluedFun β (r, zdLift hγ₀ x₀ y₀ p) (neckPt x₀ y₀ a q) = neckVal (loopR γ₀) o.T o.k β a p.1 p.2 q := by
  rw [gluedFun_neckPt hγ₀ x₀ y₀ h hβ ha (by linarith) (by linarith), neckVal, neckRem, cylX_eq _ h0,
    cylY_eq _ (by simp only; linarith)]

end Values

/-! ## 3. The remainder on the necks and on the collars -/

section Collar

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable {X : ScBanach} {U : Set (X 0)}

/-- **The remainder which is `g` near the boundary of the disks and `H₁`, `H₂` on the ends**: `g + χ_S (H - g)`, `χ_S = 0` for `s ≤ S` and
`χ_S = 1` for `s ≥ S + 1`. -/
lemma exists_collar (hU : IsScDomain X U) {H₁ H₂ : X 0 → ℝ × ℝ → Tgt N} (h₁ : IsScCyl δ h0 hmono 3 U H₁) (h₂ : IsScCyl δ h0 hmono 3 U H₂)
    (c₁ : ∀ x ∈ U, Continuous (H₁ x)) (c₂ : ∀ x ∈ U, Continuous (H₂ x))
    (p₁ : ∀ x ∈ U, ∀ s t, H₁ x (s, t + 1) = H₁ x (s, t)) (p₂ : ∀ x ∈ U, ∀ s t, H₂ x (s, t + 1) = H₂ x (s, t))
    {g : X 0 → (orbitSc N δ h0 hmono) 0} (hg : IsScSmooth U g) (S : ℝ) :
    ∃ h' : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth U h' ∧ ∀ x ∈ U, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      valP (h' x) (upP p) = valP (g x) (upP p) + edge (p.1 - S) • (H₁ x p - cylX (g x) p) ∧
      valN (h' x) (dnP p) = valN (g x) (dnP p) + edge (p.1 - S) • (H₂ x p - cylY (g x) p) := by
  have ce : Continuous fun p : ℝ × ℝ => edge (p.1 - S) := Real.smoothTransition.continuous.comp (by fun_prop)
  obtain ⟨k, hk, hv⟩ := exists_sc_of_cyl hU (H₁ := fun x p => edge (p.1 - S) • (H₁ x p - cylX (g x) p))
    (H₂ := fun x p => edge (p.1 - S) • (H₂ x p - cylY (g x) p)) ((h₁.sub hU (isScCyl_cylX hU hg)).mulS hU (cbdd_step.shift S))
    ((h₂.sub hU (isScCyl_cylY hU hg)).mulS hU (cbdd_step.shift S)) (fun x hx => ce.smul ((c₁ x hx).sub (continuous_cylX _)))
    (fun x hx => ce.smul ((c₂ x hx).sub (continuous_cylY _))) (fun x hx s t => by simp only [p₁ x hx, cylX_per])
    (fun x hx s t => by simp only [p₂ x hx, cylY_per])
  refine ⟨fun x => g x + k x, IsScSmooth.add hU hg hk, fun x hx p hp => ⟨?_, ?_⟩⟩
  · rw [valP_add_sc]
    refine congrArg (_ + ·) (((hv x hx).1 (clampP p.1) p.2).trans ?_)
    rw [show ((clampP p.1 : Ici (0 : ℝ)) : ℝ) = p.1 from max_eq_left hp]
  · rw [valN_add_sc]
    refine congrArg (_ + ·) (((hv x hx).2 (clampN p.1) (-p.2)).trans ?_)
    rw [show -((clampN p.1 : Iic (0 : ℝ)) : ℝ) = p.1 from (neg_neg _).trans (max_eq_left hp), neg_neg]

end Collar

/-! ## 4. The transformed element -/

section Transition

variable {N : ℕ}

/-- Functions `r`, `P = (c^x, c^y, m, ϑ)`, `h` (the old element), a parameter `θ` of the domain isomorphism, and the shifts `d₋`, `d₊`. -/
structure InterfaceData (o : WOrbitRN N) (X : ScBanach) (W : Type) where
  r : X 0 → ℝ
  P : X 0 → W4
  h : X 0 → (WeightedOrbit.sc o) 0
  θ : X 0 → W
  dm : X 0 → ℝ
  dp : X 0 → ℝ

/-- **The data of a transition at one interface**: the old element, a parameter `θ` of the domain isomorphism, the shifts `d₋`, `d₊`, and the
functions `A^x`, `A^y`, `U` of the normal form of the domain isomorphism on the neck. -/
structure TransData (o : WOrbitRN N) (X : ScBanach) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] extends InterfaceData o X W where
  Ax : W → ℂ
  Ay : W → ℂ
  U : W × (ℂ × ℂ) → ℂ

variable {o : WOrbitRN N} {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace TransData

variable (d : TransData o X W)

/-- The new `r`. -/
def r' (x : X 0) : ℝ := newR (d.r x) (d.dm x) (d.dp x)

/-- The new `(c^x, c^y, m, ϑ)`. -/
def P' (x : X 0) : W4 := newPar o.T o.k (d.P x) (polL (d.Ax (d.θ x))) (polL (d.Ay (d.θ x))) (d.dm x) (d.dp x)

/-- The old gluing parameter. -/
def a (x : X 0) : ℂ := parGl o.T (d.r x, d.P x)

/-- The new gluing parameter. -/
def a' (x : X 0) : ℂ := parGl o.T (d.r' x, d.P' x)

/-- The inverse of the domain isomorphism on the neck, in the coordinates `(s, t)` of the lower disk. -/
def φx (x : X 0) (c : ℂ) (p : ℝ × ℝ) : ℝ × ℝ := endMap d.Ax d.U (d.θ x) c p

/-- The inverse of the domain isomorphism on the neck, in the coordinates `(-s', -t')` of the upper disk. -/
def φy (x : X 0) (c : ℂ) (p : ℝ × ℝ) : ℝ × ℝ := endMap d.Ay (revU d.U) (d.θ x) c p

/-- The data are sc-smooth near `x₀`, `r(x₀) = 0`, and `U(w, 0) = 0`. -/
structure SmoothAt [FiniteDimensional ℝ W] (O : Set (X 0)) (x₀ : X 0) : Prop where
  isOpen : IsOpen O
  mem : x₀ ∈ O
  r : IsScSmooth (F := ScBanach.const ℝ) O d.r
  P : IsScSmooth (F := ScBanach.const W4) O d.P
  h : IsScSmooth O d.h
  θ : IsScSmooth (F := ScBanach.const W) O d.θ
  dm : IsScSmooth (F := ScBanach.const ℝ) O d.dm
  dp : IsScSmooth (F := ScBanach.const ℝ) O d.dp
  Ax : ∀ᶠ w in 𝓝 (d.θ x₀), ContDiffAt ℝ ∞ d.Ax w
  Ay : ∀ᶠ w in 𝓝 (d.θ x₀), ContDiffAt ℝ ∞ d.Ay w
  U : ∀ᶠ z in 𝓝 (d.θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ d.U z
  U_zero : ∀ᶠ w in 𝓝 (d.θ x₀), d.U (w, 0) = 0
  r_zero : d.r x₀ = 0

end TransData

/-- `r` as a point of `[0, 1)`. -/
def toI (r : ℝ) : Ico (0 : ℝ) 1 := if h : r ∈ Ico (0 : ℝ) 1 then ⟨r, h⟩ else ⟨0, le_rfl, one_pos⟩

lemma coe_toI {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : (toI r : ℝ) = r := by rw [toI, dif_pos ⟨h0, h1⟩]

variable {D D' : DiskPair} {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (x₀' : D'.X.Dec) (y₀' : D'.Y.Dec) (d : TransData o X W)

/-- The old element `(r, Ξ(c^x, c^y, m, ϑ) + h)` of `[0,1) × Z_D`. -/
def oldPt (x : X 0) : Ico (0 : ℝ) 1 × ZD D o := (toI (d.r x), zdLift hγ₀ x₀ y₀ ((d.P x, d.h x) : (zdSc o) 0))

/-- **The new element at `r = 0`** (12.2): a pair of maps with the new angle, which is `(-d₋) ∗ (ũ^x ∘ φ⁻¹)` and `(-d₊) ∗ (ũ^y ∘ φ⁻¹)` for
`s̃ ≥ S₁`, `-s̃' ≥ S₁`, and which has the remainder `g` for `s̃ ≤ S₂`, `-s̃' ≤ S₂`. -/
structure IsNodeTransition (S₁ S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (x : X 0) (u : ZD D' o) : Prop where
  angle : u.1.2.1 = ang x₀' ((-((d.P' x).2.2.2 : S1)) +ᵥ y₀')
  neckX : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → u.1.1 (sigmaP x₀' (upP p)) = tShift (-d.dm x) ((oldPt hγ₀ x₀ y₀ d x).2.1.1 (sigmaP x₀ (upP (d.φx x 0 p))))
  neckY : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → u.1.2.2 (sigmaN y₀' (dnP p)) = tShift (-d.dp x) ((oldPt hγ₀ x₀ y₀ d x).2.1.2.2 (sigmaN y₀ (dnP (d.φy x 0 p))))
  collarX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → u.1.1 (sigmaP x₀' (upP p)) = stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 p + valP g (upP p)
  collarY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → u.1.2.2 (sigmaN y₀' (dnP p)) =
    stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' x).2.1 ((d.P' x).2.2.1 + o.k * (d.P' x).2.2.2) p + valN g (dnP p)

variable (β) in
/-- **The new element at `r > 0`** (12.2): an element `(a', w')` of `Ẋ_{D'}` with the new gluing parameter, such that `w' = (-d₋) ∗ (w ∘ φ⁻¹)` for
`S₁ ≤ s̃ ≤ R' - S₁`, and which has the remainder `g` for `s̃ ≤ S₂` and `s̃ ≥ R' - S₂`. -/
structure IsGluedTransition (S₁ S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (x : X 0) (w : XDot D' o hβ') : Prop where
  par : GluePar.coord x₀' y₀' (XDot.par hβ' w) = d.a' x
  neck : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → p.1 ≤ glLength (d.a' x) - S₁ → XDot.map hβ' w (neckPt x₀' y₀' (d.a' x) p) =
    tShift (-d.dm x) (gluedFun β (oldPt hγ₀ x₀ y₀ d x) (neckPt x₀ y₀ (d.a x) (d.φx x (d.a' x) p)))
  collarX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → XDot.map hβ' w (neckPt x₀' y₀' (d.a' x) p) =
    stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 p + valP g (upP p)
  collarY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S₂ → XDot.map hβ' w (neckPt x₀' y₀' (d.a' x) (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2)) =
    tShift (expProfile (d.r' x)) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' x).2.1 ((d.P' x).2.2.1 + o.k * (d.P' x).2.2.2) p + valN g (dnP p))

variable (β) in
/-- **The transformed element** of `Y_{D'}`. -/
def IsTransition (S₁ S₂ : ℝ) (g : (WeightedOrbit.sc o) 0) (x : X 0) (y' : YD D' o hβ') : Prop :=
  (d.r x = 0 → ∃ u, y' = YD.node hβ' u ∧ IsNodeTransition hγ₀ x₀ y₀ x₀' y₀' d S₁ S₂ g x u) ∧
  (0 < d.r x → ∃ (r : Ioo (0 : ℝ) 1) (w : XDot D' o hβ'), (r : ℝ) = d.r' x ∧ y' = YD.glued hβ' (r, w) ∧
    IsGluedTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d S₁ S₂ g x w)

/-! ## 5. The lift -/

lemma toI_mem_vSet {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {p : (zdSc o) 0} (h : (r, p.1) ∈ parOpen o.T) :
    (toI r, zdLift hγ₀ x₀ y₀ p) ∈ vSet D o := by
  change ((toI r : ℝ), zdC (zdLift hγ₀ x₀ y₀ p)) ∈ lengthDomain o.T
  rw [zdC_zdLift, coe_toI h0 h1, lengthDomain_eq o.T_pos]
  exact ⟨h, h0, h1⟩

/-- The new element `(r', Ξ(c̃^x, c̃^y, m̃, ϑ̃) + h')` of `[0,1) × Z_{D'}`. -/
def newPt (x : X 0) (h' : (WeightedOrbit.sc o) 0) : Ico (0 : ℝ) 1 × ZD D' o := (toI (d.r' x), zdLift hγ₀ x₀' y₀' ((d.P' x, h') : (zdSc o) 0))

variable [FiniteDimensional ℝ W] {O : Set (X 0)} {z₀ : X 0}

include hβ in
/-- **The lift at one interface** (12.2).  Let the data be sc-smooth near `z₀`, `r(z₀) = 0`.  Then there is a number `T₁` such that for every
`S ≥ T₁` there is a neighbourhood `O₁` of `z₀` with the following properties.
1. `r'` and `(c̃^x, c̃^y, m̃, ϑ̃)` are sc-smooth on `O₁`, and for `r ≥ 0` the elements `(r, u)` and `(r', u')` belong to `𝒱`, with `r' = 0` iff `r = 0`.
2. For every sc-smooth function `g` on an open `O' ⊆ O₁` with values in `H^{3,δ}` (the remainder near the boundary of the disks) there is an sc-smooth `h'` such that
   `⊕̄'(r', Ξ(c̃^x, c̃^y, m̃, ϑ̃) + h')` is the transformed element on the necks `s̃ ≥ S + 1` and has the remainder `g` for `s̃ ≤ S`, and
3. every element which is the transformed element on the necks `s̃ ≥ S` and has the remainder `g` for `s̃ ≤ S + 1` is this element. -/
theorem exists_interfaceLift (hδ : ∀ m, o.δ m < 2 * Real.pi) (hd : d.SmoothAt O z₀) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ S, T₁ ≤ S → ∃ O₁ : Set (X 0), IsOpen O₁ ∧ z₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      IsScSmooth (F := ScBanach.const ℝ) O₁ d.r' ∧ IsScSmooth (F := ScBanach.const W4) O₁ d.P' ∧
      (∀ x ∈ O₁, 0 ≤ d.r x → d.r x < 1 ∧ 0 ≤ d.r' x ∧ d.r' x < 1 ∧ (d.r' x = 0 ↔ d.r x = 0) ∧ oldPt hγ₀ x₀ y₀ d x ∈ vSet D o) ∧
      ∀ O' ⊆ O₁, IsOpen O' → ∀ g : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O' g → ∃ h' : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O' h' ∧
        ∀ x ∈ O', 0 ≤ d.r x → newPt hγ₀ x₀' y₀' d x (h' x) ∈ vSet D' o ∧
          IsTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d (S + 1) S (g x) x (glueBar hβ' (newPt hγ₀ x₀' y₀' d x (h' x))) ∧
          ∀ y' : YD D' o hβ', IsTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d S (S + 1) (g x) x y' → y' = glueBar hβ' (newPt hγ₀ x₀' y₀' d x (h' x)) := by
  obtain ⟨O₂, hO₂, hz₂, hs₂, hr', hP', T₁, H₁, H₂, hT₁, hH₁, hH₂, key⟩ := exists_neckFamily (N := N) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    hδ hβ hβ' (contDiff_loop hγ₀) (loopR_per γ₀) o.T_pos o.k hd.isOpen hd.mem hd.Ax hd.Ay hd.U hd.U_zero hd.r hd.P hd.h hd.θ hd.dm hd.dp hd.r_zero
  refine ⟨T₁, hT₁, fun S hS => ?_⟩
  have hr0' : d.r' z₀ = 0 := by rw [TransData.r', hd.r_zero, newR, orbitRho_zero]
  have ca : ContinuousAt d.a' z₀ := by
    refine ContinuousAt.comp (g := parGl o.T) (f := fun x => (d.r' x, d.P' x)) ?_ ((continuousAt_of_isScSmooth hO₂ hz₂ hr').prodMk
      (continuousAt_of_isScSmooth hO₂ hz₂ hP'))
    exact (contDiffOn_parGl o.T).continuousOn.continuousAt ((isOpen_parOpen o.T).mem_nhds (key z₀ hz₂).2.1.2.2.2.2)
  have ha0 : d.a' z₀ = 0 := by rw [TransData.a', hr0']; exact orbitGluing_zero _ _ _
  obtain ⟨O₁, hO₁s, hO₁, hz₁⟩ := _root_.mem_nhds_iff.1 ((hO₂.eventually_mem hz₂).and
    (ca.norm.eventually (gt_mem_nhds (by beta_reduce; rw [ha0, norm_zero]; exact stepRad_pos ⌈S + 2⌉₊))))
  have hd₁ := isScDomain_open (X := X) hO₁
  have k₁ : O₁ ⊆ O₂ := fun x hx => (hO₁s hx).1
  have pos : ∀ x ∈ O₁, 0 ≤ d.r x → d.r x < 1 ∧ 0 ≤ d.r' x ∧ d.r' x < 1 ∧ (d.r' x = 0 ↔ d.r x = 0) := fun x hx h0 => by
    obtain ⟨-, ⟨-, i2, i3, i4, -⟩, -, -⟩ := key x (k₁ hx)
    refine ⟨i3, ?_⟩
    rcases h0.eq_or_lt with h | h
    · have e : d.r' x = 0 := by rw [TransData.r', ← h, newR, orbitRho_zero]
      exact ⟨e.ge, i4, fun _ => h.symm, fun _ => e⟩
    · have e : 0 < d.r' x := orbitRho_pos h i2
      exact ⟨e.le, i4, fun h' => absurd h' e.ne', fun h' => absurd h' h.ne'⟩
  refine ⟨O₁, hO₁, hz₁, k₁.trans hs₂, IsScSmooth.of_subset hd₁ k₁ hr', IsScSmooth.of_subset hd₁ k₁ hP', fun x hx h0 => ?_, fun O' hs' hO' g hg => ?_⟩
  · obtain ⟨j1, j2, j3, j4⟩ := pos x hx h0
    exact ⟨j1, j2, j3, j4, toI_mem_vSet hγ₀ x₀ y₀ h0 j1 (key x (k₁ hx)).2.1.1⟩
  have hd' := isScDomain_open (X := X) hO'
  have k' : O' ⊆ O₂ := hs'.trans k₁
  obtain ⟨h', hh', hv⟩ := exists_collar hd' (hH₁.mono hd' k' (IsScSmooth.of_subset hd' k')) (hH₂.mono hd' k' (IsScSmooth.of_subset hd' k'))
    (fun x hx => (key x (k' hx)).1.1) (fun x hx => (key x (k' hx)).1.2.1) (fun x hx => (key x (k' hx)).1.2.2.1)
    (fun x hx => (key x (k' hx)).1.2.2.2) hg S
  refine ⟨h', hh', fun x hx' h0 => ?_⟩
  have hx : x ∈ O₁ := hs' hx'
  obtain ⟨-, ⟨i1, i2, i3, i4, i5⟩, kp, kn⟩ := key x (k₁ hx)
  obtain ⟨-, j2, -, j4⟩ := pos x hx h0
  have hmem : newPt hγ₀ x₀' y₀' d x (h' x) ∈ vSet D' o := toI_mem_vSet hγ₀ x₀' y₀' j2 i4 i5
  have hS1 : 1 ≤ S := hT₁.trans hS
  -- the values of `h'`
  have vL : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S → valP (h' x) (upP p) = valP (g x) (upP p) ∧ valN (h' x) (dnP p) = valN (g x) (dnP p) := fun p h1 h2 => by
    obtain ⟨u1, u2⟩ := hv x hx' p h1
    rw [edge_zero (by linarith), zero_smul, add_zero] at u1 u2
    exact ⟨u1, u2⟩
  have vR : ∀ p : ℝ × ℝ, S + 1 ≤ p.1 → valP (h' x) (upP p) = H₁ x p ∧ valN (h' x) (dnP p) = H₂ x p := fun p h1 => by
    obtain ⟨u1, u2⟩ := hv x hx' p (by linarith)
    rw [edge_one (by linarith), one_smul] at u1 u2
    rw [cylX_eq _ (by linarith)] at u1
    rw [cylY_eq _ (by linarith)] at u2
    exact ⟨u1.trans (by abel), u2.trans (by abel)⟩
  have vM : ∀ p : ℝ × ℝ, S ≤ p.1 → (valP (g x) (upP p) = H₁ x p → valP (h' x) (upP p) = valP (g x) (upP p)) ∧
      (valN (g x) (dnP p) = H₂ x p → valN (h' x) (dnP p) = valN (g x) (dnP p)) := fun p h1 => by
    obtain ⟨u1, u2⟩ := hv x hx' p (by linarith)
    rw [cylX_eq _ (by linarith)] at u1
    rw [cylY_eq _ (by linarith)] at u2
    exact ⟨fun h => by rw [u1, ← h, sub_self, smul_zero, add_zero], fun h => by rw [u2, ← h, sub_self, smul_zero, add_zero]⟩
  -- the values of the new element for `r > 0`
  have hG : 0 < d.r x → newPt hγ₀ x₀' y₀' d x (h' x) ∈ vPos D' o ∧ d.a' x ≠ 0 ∧ S + 2 < glLength (d.a' x) / 2 ∧
      GluePar.coord x₀' y₀' (XDot.par hβ' (gluedPt hβ' (newPt hγ₀ x₀' y₀' d x (h' x)))) = d.a' x ∧
      (∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ S + 1 → XDot.map hβ' (gluedPt hβ' (newPt hγ₀ x₀' y₀' d x (h' x))) (neckPt x₀' y₀' (d.a' x) q) =
        stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 q + valP (h' x) (upP q)) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S + 1 → XDot.map hβ' (gluedPt hβ' (newPt hγ₀ x₀' y₀' d x (h' x)))
          (neckPt x₀' y₀' (d.a' x) (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2)) = tShift (expProfile (d.r' x))
        (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' x).2.1 ((d.P' x).2.2.1 + o.k * (d.P' x).2.2.2) p + valN (h' x) (dnP p))) ∧
      (∀ q : ℝ × ℝ, S + 1 ≤ q.1 → q.1 ≤ glLength (d.a' x) - (S + 1) →
        XDot.map hβ' (gluedPt hβ' (newPt hγ₀ x₀' y₀' d x (h' x))) (neckPt x₀' y₀' (d.a' x) q) =
          tShift (-d.dm x) (gluedFun β (oldPt hγ₀ x₀ y₀ d x) (neckPt x₀ y₀ (d.a x) (d.φx x (d.a' x) q)))) ∧
      (∀ q : ℝ × ℝ, S ≤ q.1 → q.1 ≤ glLength (d.a' x) - S → stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 q +
          (β' (q.1 - glLength (d.a' x) / 2) • H₁ x q + β' (-(q.1 - glLength (d.a' x) / 2)) • H₂ x (glLength (d.a' x) - q.1, glTwist (d.a' x) - q.2)) =
        tShift (-d.dm x) (gluedFun β (oldPt hγ₀ x₀ y₀ d x) (neckPt x₀ y₀ (d.a x) (d.φx x (d.a' x) q)))) ∧
      ∀ (p : ℝ × ℝ) (v : Tgt N), tShift (expProfile (d.r' x)) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' x).2.1
          ((d.P' x).2.2.1 + o.k * (d.P' x).2.2.2) p + v) =
        stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) + v := fun hr0 => by
    have hrp : 0 < d.r' x := lt_of_le_of_ne j2 fun h => hr0.ne' (j4.1 h.symm)
    have hvp : newPt hγ₀ x₀' y₀' d x (h' x) ∈ vPos D' o := ⟨hmem, by change 0 < (toI (d.r' x) : ℝ); rwa [coe_toI j2 i4]⟩
    have hvo : oldPt hγ₀ x₀ y₀ d x ∈ vPos D o := ⟨toI_mem_vSet hγ₀ x₀ y₀ h0 i3 i1, by change 0 < (toI (d.r x) : ℝ); rwa [coe_toI h0 i3]⟩
    have hne : d.a' x ≠ 0 := fun h => hrp.ne' ((orbitGluing_eq_zero_iff i5.1 _).1 h)
    have hbig : S + 2 < glLength (d.a' x) / 2 := (Nat.le_ceil _).trans_lt (lt_half_glLength hne (hO₁s hx).2)
    have ea' : d.a' x = parGl o.T ((toI (d.r' x) : ℝ), d.P' x) := by rw [coe_toI j2 i4]; rfl
    have ea : d.a x = parGl o.T ((toI (d.r x) : ℝ), d.P x) := by rw [coe_toI h0 i3]; rfl
    have G : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ glLength (d.a' x) → XDot.map hβ' (gluedPt hβ' (newPt hγ₀ x₀' y₀' d x (h' x))) (neckPt x₀' y₀' (d.a' x) q) =
        stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 q + (β' (q.1 - glLength (d.a' x) / 2) • valP (h' x) (upP q) +
          β' (-(q.1 - glLength (d.a' x) / 2)) • valN (h' x) (dnP (glLength (d.a' x) - q.1, glTwist (d.a' x) - q.2))) := fun q h1 h2 =>
      (congrFun (map_gluedPt hβ' hvp) _).trans (gluedFun_neckPt hγ₀ x₀' y₀' hvp hβ' ea' h1 h2)
    have E : ∀ q : ℝ × ℝ, S ≤ q.1 → q.1 ≤ glLength (d.a' x) - S → stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 q +
          (β' (q.1 - glLength (d.a' x) / 2) • H₁ x q + β' (-(q.1 - glLength (d.a' x) / 2)) • H₂ x (glLength (d.a' x) - q.1, glTwist (d.a' x) - q.2)) =
        tShift (-d.dm x) (gluedFun β (oldPt hγ₀ x₀ y₀ d x) (neckPt x₀ y₀ (d.a x) (d.φx x (d.a' x) q))) := fun q h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := kp hr0 (d.a x) (d.a' x) (d.P' x) rfl rfl rfl q (by linarith) (by linarith)
      exact e3.trans (congrArg (tShift (-d.dm x)) (gluedFun_eq_neckVal hγ₀ x₀ y₀ hvo hβ ea e1 e2).symm)
    have Q : ∀ (p : ℝ × ℝ) (v : Tgt N), tShift (expProfile (d.r' x)) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' x).2.1
          ((d.P' x).2.2.1 + o.k * (d.P' x).2.2.2) p + v) =
        stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) + v := fun p v => by
      have e4 := stdEnd_rev (k := o.k) (loopR_per γ₀) o.T_pos hrp i5.1 0 (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2)
      have e5 : ((glLength (parGl o.T (d.r' x, d.P' x)) - (glLength (d.a' x) - p.1), glTwist (parGl o.T (d.r' x, d.P' x)) - (glTwist (d.a' x) - p.2) + ((0 : ℤ) : ℝ)) :
          ℝ × ℝ) = p := Prod.ext (sub_sub_cancel _ _) (by simp only [Int.cast_zero, add_zero]; exact sub_sub_cancel _ _)
      refine (congrArg (fun u => tShift (expProfile (d.r' x)) (u + v)) ((congrArg _ e5).symm.trans e4)).trans ?_
      have e7 : ∀ a b c : ℝ, a - c + b + c = a + b := fun a b c => by ring
      refine Prod.ext (e7 _ _ _) ?_
      · change _ - (0 : RN N) + _ = _ + _
        rw [sub_zero]; rfl
    refine ⟨hvp, hne, hbig, ?_, fun q h1 h2 => ?_, fun p h1 h2 => ?_, fun q h1 h2 => ?_, E, Q⟩
    · rw [par_gluedPt hβ' hvp]
      exact (coord_aBar_zdLift hγ₀ x₀' y₀' hmem).trans ea'.symm
    · rw [G q h1 (by linarith), hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]
    · rw [G _ (by simp only; linarith) (by simp only; linarith), hβ'.zero_of_ge (by simp only; linarith), hβ'.one_of_le _ (by simp only; linarith),
        one_smul, zero_smul, zero_add, Q]
      simp only [sub_sub_cancel]
    · rw [G q (by linarith) (by linarith), (vR q h1).1, (vR _ (by simp only; linarith)).2]
      exact E q (by linarith) (by linarith)
  refine ⟨hmem, ⟨fun hr0 => ?_, fun hr0 => ?_⟩, fun y' hy' => ?_⟩
  · -- `r = 0`, the element
    have kn' := kn hr0 _ rfl
    refine ⟨_, glueBar_node hβ' ((coe_toI j2 i4).trans (j4.2 hr0)), rfl, fun p hp => ?_, fun p hp => ?_, fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩
    · obtain ⟨⟨e1, e2⟩, -⟩ := kn' p (by linarith)
      refine (zdLift_up hγ₀ x₀' y₀' _ (by linarith)).trans ?_
      refine Eq.trans ?_ (congrArg (tShift (-d.dm x)) (zdLift_up hγ₀ x₀ y₀ ((d.P x, d.h x) : (zdSc o) 0) (zero_le_one.trans e1)).symm)
      rw [(vR p hp).1, ← cylX_eq _ e1]
      exact e2
    · obtain ⟨-, ⟨e1, e2⟩⟩ := kn' p (by linarith)
      refine (zdLift_dn hγ₀ x₀' y₀' _ (by linarith)).trans ?_
      refine Eq.trans ?_ (congrArg (tShift (-d.dp x)) (zdLift_dn hγ₀ x₀ y₀ ((d.P x, d.h x) : (zdSc o) 0) (zero_le_one.trans e1)).symm)
      rw [(vR p hp).2, ← cylY_eq _ e1]
      exact e2
    · refine (zdLift_up hγ₀ x₀' y₀' _ h1).trans ?_
      rw [(vL p h1 h2).1]
    · refine (zdLift_dn hγ₀ x₀' y₀' _ h1).trans ?_
      rw [(vL p h1 h2).2]
  · -- `r > 0`, the element
    obtain ⟨hvp, hne, hbig, g1, g2, g3, g4, -, -⟩ := hG hr0
    refine ⟨_, _, ?_, glueBar_glued hβ' hvp.2, g1, fun p h1 h2 => g4 p h1 h2, fun p h1 h2 => ?_, fun p h1 h2 => ?_⟩
    · exact (coe_posPart hvp.2).trans (coe_toI j2 i4)
    · rw [g2 p h1 (by linarith), (vL p h1 h2).1]
    · rw [g3 p h1 (by linarith), (vL p h1 h2).2]
  · rcases h0.eq_or_lt with hr0 | hr0
    · -- `r = 0`, the uniqueness
      obtain ⟨u, rfl, hu⟩ := hy'.1 hr0.symm
      refine Eq.trans ?_ (glueBar_node hβ' ((coe_toI j2 i4).trans (j4.2 hr0.symm))).symm
      have kn' := kn hr0.symm _ rfl
      refine congrArg (YD.node hβ') (Subtype.ext (Prod.ext (funext fun z => ?_) (Prod.ext hu.angle (funext fun z => ?_))))
      · obtain ⟨z, rfl⟩ := (sigmaP x₀').surjective z
        obtain ⟨p, hp, rfl, -⟩ := exists_upP z
        refine Eq.trans ?_ (zdLift_up hγ₀ x₀' y₀' ((d.P' x, h' x) : (zdSc o) 0) hp).symm
        rcases le_total p.1 S with h | h
        · rw [(vL p hp h).1]; exact hu.collarX p hp (by linarith)
        obtain ⟨⟨e1, e2⟩, -⟩ := kn' p (by linarith)
        have e3 := (hu.neckX p h).trans (congrArg (tShift (-d.dm x)) (zdLift_up hγ₀ x₀ y₀ ((d.P x, d.h x) : (zdSc o) 0) (zero_le_one.trans e1)))
        rw [cylX_eq _ e1] at e2
        have e4 := e3.trans e2.symm
        rcases le_total p.1 (S + 1) with h' | h'
        · have e5 := (hu.collarX p hp h').symm.trans e4
          rw [(vM p h).1 (add_left_cancel e5)]
          exact hu.collarX p hp h'
        · rw [(vR p h').1]; exact e4
      · obtain ⟨z, rfl⟩ := (sigmaN y₀').surjective z
        obtain ⟨p, hp, rfl, -⟩ := exists_dnP z
        refine Eq.trans ?_ (zdLift_dn hγ₀ x₀' y₀' ((d.P' x, h' x) : (zdSc o) 0) hp).symm
        rcases le_total p.1 S with h | h
        · rw [(vL p hp h).2]; exact hu.collarY p hp (by linarith)
        obtain ⟨-, ⟨e1, e2⟩⟩ := kn' p (by linarith)
        have e3 := (hu.neckY p h).trans (congrArg (tShift (-d.dp x)) (zdLift_dn hγ₀ x₀ y₀ ((d.P x, d.h x) : (zdSc o) 0) (zero_le_one.trans e1)))
        rw [cylY_eq _ e1] at e2
        have e4 := e3.trans e2.symm
        rcases le_total p.1 (S + 1) with h' | h'
        · have e5 := (hu.collarY p hp h').symm.trans e4
          rw [(vM p h).2 (add_left_cancel e5)]
          exact hu.collarY p hp h'
        · rw [(vR p h').2]; exact e4
    · -- `r > 0`, the uniqueness
      obtain ⟨hvp, hne, hbig, g1, g2, g3, g4, g5, g6⟩ := hG hr0
      obtain ⟨ρ, w, hρ, rfl, hw⟩ := hy'.2 hr0
      refine Eq.trans ?_ (glueBar_glued hβ' hvp.2).symm
      have hpar : XDot.par hβ' w = XDot.par hβ' (gluedPt hβ' (newPt hγ₀ x₀' y₀' d x (h' x))) := coord_injective x₀' y₀' (hw.par.trans g1.symm)
      refine congrArg (YD.glued hβ') (Prod.ext (Subtype.ext ?_) (XDot.ext' hβ' hpar ?_))
      · exact hρ.trans ((coe_posPart hvp.2).trans (coe_toI j2 i4)).symm
      refine ext_twoPt (XDot.abs_ne hβ' w) (XDot.map_zero hβ' w) (by rw [hpar]; exact XDot.map_zero hβ' _) x₀' y₀' fun z hz => ?_
      obtain ⟨q, hq, rfl, hqz⟩ := exists_upP z
      have eR : expProfile (XDot.par hβ' w).abs = glLength (d.a' x) := (glLength_coord x₀' y₀' _).symm.trans (congrArg glLength hw.par)
      rw [twoPt_eq_neckPt x₀' y₀' hq hz eR hw.par]
      have hq' : q.1 ≤ glLength (d.a' x) := by rw [← eR, hqz]; exact hz
      change XDot.map hβ' w _ = XDot.map hβ' (gluedPt hβ' _) _
      rcases le_total q.1 (S + 1) with h | h
      · -- the collar in the lower disk
        rw [g2 q hq h, hw.collarX q hq h]
        rcases le_total q.1 S with h' | h'
        · rw [(vL q hq h').1]
        · have e1 := (hw.neck q h' (by linarith)).trans (g5 q h' (by linarith)).symm
          rw [hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero, hw.collarX q hq h] at e1
          rw [(vM q h').1 (add_left_cancel e1)]
      rcases le_total q.1 (glLength (d.a' x) - (S + 1)) with h1 | h1
      · rw [g4 q h h1, hw.neck q (by linarith) (by linarith)]
      · -- the collar in the upper disk
        obtain ⟨p, rfl⟩ : ∃ p : ℝ × ℝ, q = (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) :=
          ⟨(glLength (d.a' x) - q.1, glTwist (d.a' x) - q.2), Prod.ext (sub_sub_cancel _ _).symm (sub_sub_cancel _ _).symm⟩
        simp only at hq hq' h h1
        have hp0 : 0 ≤ p.1 := by linarith
        have hp1 : p.1 ≤ S + 1 := by linarith
        rw [g3 p hp0 hp1, hw.collarY p hp0 hp1]
        rcases le_total p.1 S with h' | h'
        · rw [(vL p hp0 h').2]
        · have e1 := (hw.neck (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) (by linarith) (by linarith)).trans
            (g5 (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2) (by linarith) (by linarith)).symm
          rw [hβ'.zero_of_ge (by linarith), hβ'.one_of_le _ (by linarith), one_smul, zero_smul, zero_add,
            hw.collarY p hp0 hp1, g6] at e1
          simp only [sub_sub_cancel] at e1
          rw [(vM p h').2 (add_left_cancel e1)]

/-! ## 6. The transition is sc-smooth -/

universe u

include hβ in
/-- **The transition at one interface is sc-smooth** (12.2, 12.3 for one interface).  Let the data be sc-smooth near `z₀`, `r(z₀) = 0`, and
`T₁`, `S`, `O₁` as in `exists_interfaceLift`.  Let `f : Z → X` be sc-smooth on an open subset `U'` of an M-polyfold, with values in `O' ∩ {r ≥ 0}`, `O' ⊆ O₁` open, let `g` be
sc-smooth on `O'`, and let `y'(z) ∈ Y_{D'}` be the transformed element for `f(z)`: on the necks `s̃ ≥ S` it is given by the domain isomorphism and the shifts, and
on the collars `s̃ ≤ S + 1` of the disks it has the remainder `g(f(z))`.  Then
1. `y' : U' → Y_{D'}` is sc-smooth;
2. on the open set `U' ∩ y'⁻¹(𝒲)`, which contains the points with `r = 0`, the coretraction `K(y'(z)) ∈ 𝒱'` is sc-smooth in `z`, `⊕̄'(K(y'(z))) = y'(z)`, and
   `K(y'(z))` is the image of the lift `(r', Ξ(c̃^x, c̃^y, m̃, ϑ̃) + h')` under the retraction `K ∘ ⊕̄'`. -/
theorem interface_transition (hδ : ∀ m, o.δ m < 2 * Real.pi) (hd : d.SmoothAt O z₀) (A : AveragingCoordinate (orbitLoop hγ₀)) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ S, T₁ ≤ S → ∃ O₁ : Set (X 0), IsOpen O₁ ∧ z₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      ∀ O' ⊆ O₁, IsOpen O' → ∀ g : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O' g → ∃ h' : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O' h' ∧
        ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] (R : MPolyfold Z) (f : Z → X 0) (U' : Set Z),
          R.IsScSmoothOn (scPolyfold X) f U' → (∀ z ∈ U', f z ∈ O' ∧ 0 ≤ d.r (f z)) → ∀ y' : Z → YD D' o hβ',
          (∀ z ∈ U', IsTransition β hβ' hγ₀ x₀ y₀ x₀' y₀' d S (S + 1) (g (f z)) (f z) (y' z)) →
          R.IsScSmoothOn (yPolyfold D' o hβ') y' U' ∧
          R.IsScSmoothOn (izPolyfold D' o) (fun z => corK hβ' hγ₀ A (y' z)) (U' ∩ y' ⁻¹' wSet hβ' hγ₀ A) ∧
          (∀ z ∈ U', d.r (f z) = 0 → y' z ∈ wSet hβ' hγ₀ A) ∧
          ∀ z ∈ U', corK hβ' hγ₀ A (y' z) ∈ vSet D' o ∧ glueBar hβ' (corK hβ' hγ₀ A (y' z)) = y' z ∧
            corK hβ' hγ₀ A (y' z) = corK hβ' hγ₀ A (glueBar hβ' (newPt hγ₀ x₀' y₀' d (f z) (h' (f z)))) := by
  obtain ⟨T₁, hT₁, key⟩ := exists_interfaceLift hβ hβ' hγ₀ x₀ y₀ x₀' y₀' d hδ hd
  refine ⟨T₁, hT₁, fun S hS => ?_⟩
  obtain ⟨O₁, hO₁, hz₁, hs₁, hr', hP', hpos, hg⟩ := key S hS
  refine ⟨O₁, hO₁, hz₁, hs₁, fun O' hs' hO' g hgs => ?_⟩
  obtain ⟨h', hh', hv⟩ := hg O' hs' hO' g hgs
  refine ⟨h', hh', fun {Z} _ _ _ R f U' hf hfO y' hy' => ?_⟩
  have e : ∀ z ∈ U', y' z = glueBar hβ' (newPt hγ₀ x₀' y₀' d (f z) (h' (f z))) := fun z hz =>
    (hv (f z) (hfO z hz).1 (hfO z hz).2).2.2 _ (hy' z hz)
  have hm' : MapsTo f U' O' := fun z hz => (hfO z hz).1
  have hm : MapsTo f U' O₁ := fun z hz => hs' (hfO z hz).1
  have s1 : R.IsScSmoothOn icoPolyfold (fun z => toI (d.r' (f z))) U' := isScSmoothOn_ico_iff.2
    ((IsScSmoothOn.comp (isScSmoothOn_sc hO₁ hr') hf hm).congr fun z hz => by
      obtain ⟨-, j1, j2, -⟩ := hpos (f z) (hs' (hfO z hz).1) (hfO z hz).2
      exact (coe_toI j1 j2).symm)
  have s2 : R.IsScSmoothOn (zdPolyfold D' o) (fun z => zdLift hγ₀ x₀' y₀' ((d.P' (f z), h' (f z)) : (zdSc o) 0)) U' :=
    IsScSmoothOn.comp (g := zdLift hγ₀ x₀' y₀') (f := fun z => ((d.P' (f z), h' (f z)) : (zdSc o) 0)) (isScSmoothMap_zdLift hγ₀ x₀' y₀')
      (isScSmoothOn_sc_pair (IsScSmoothOn.comp (isScSmoothOn_sc hO₁ hP') hf hm)
      (IsScSmoothOn.comp (isScSmoothOn_sc hO' hh') hf hm')) (mapsTo_univ _ _)
  have s3 : R.IsScSmoothOn (yPolyfold D' o hβ') y' U' := (IsScSmoothOn.comp (isScSmoothOn_glueBar hβ') (IsScSmoothOn.prodMk s1 s2)
    fun z hz => (hv (f z) (hfO z hz).1 (hfO z hz).2).1).congr fun z hz => (e z hz).symm
  have hW := s3.continuousOn.isOpen_inter_preimage hf.isOpen (isOpen_wSet hβ' hγ₀ A)
  refine ⟨s3, IsScSmoothOn.comp (isScSmoothOn_corK hβ' hγ₀ A) (s3.mono hW inter_subset_left) fun z hz => hz.2, fun z hz h0 => ?_, fun z hz =>
    ⟨corK_mem_vSet hβ' hγ₀ A _, glueBar_corK hβ' hγ₀ A _, congrArg _ (e z hz)⟩⟩
  obtain ⟨u, hu, -⟩ := (hy' z hz).1 h0
  rw [hu]; exact node_mem_wSet hβ' hγ₀ A u

end Transition

/-! ## 7. An example of the data -/

section Example

variable {N : ℕ} (o : WOrbitRN N)

/-- Data in which everything depends on the parameters: `X = ℝ × ℝ⁴ × H^{3,δ}` with `r`, `P`, `h` the coordinates, `θ = P`,
`A^x = c^x`, `A^y = i c^y`, `U = Z + ζ + Z ζ`, `d₋ = r`, `d₊ = c^x`. -/
def exampleTransData : TransData o (rParSc o) W4 where
  r q := q.1.1
  P q := q.1.2
  h q := q.2
  θ q := q.1.2
  dm q := q.1.1
  dp q := q.1.2.1
  Ax w := (w.1 : ℂ)
  Ay w := Complex.I * (w.2.1 : ℂ)
  U z := z.2.1 + z.2.2 + z.2.1 * z.2.2

theorem exampleTransData_smoothAt {z₀ : (rParSc o) 0} (h0 : z₀.1.1 = 0) : (exampleTransData o).SmoothAt univ z₀ := by
  have hu := isScDomain_univ (rParSc o)
  have h1 : IsScSmooth (F := ScBanach.const (ℝ × W4)) univ fun q : (rParSc o) 0 => q.1 := (fstSc _ _).isScSmooth hu
  have hc : ∀ {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {k : ℝ × W4 → P'}, ContDiff ℝ ∞ k →
      IsScSmooth (F := ScBanach.const P') univ fun q : (rParSc o) 0 => k q.1 := fun hk => isScSmooth_contDiff_comp hu h1 hk
  have c1 : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  refine ⟨isOpen_univ, mem_univ _, hc contDiff_fst, hc contDiff_snd, (sndSc _ _).isScSmooth hu, hc contDiff_snd, hc contDiff_fst,
    hc (contDiff_fst.comp contDiff_snd), Eventually.of_forall fun w => ?_, Eventually.of_forall fun w => ?_, Eventually.of_forall fun z => ?_,
    Eventually.of_forall fun w => ?_, h0⟩
  · exact (c1.comp contDiff_fst).contDiffAt
  · exact (contDiff_const.mul (c1.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  · have h : ContDiff ℝ ∞ fun z : W4 × (ℂ × ℂ) => z.2.1 + z.2.2 + z.2.1 * z.2.2 := by fun_prop
    exact h.contDiffAt
  · simp [exampleTransData]

/-- **The hypotheses can be satisfied**: for the doubly covered circle in `ℝ²` with the weights `1 - 1/(m + 2) < 2π`, near the point `r = 0`,
`c^x = c^y = 1`, where `A^x = 1`, `A^y = i`, there are transformed elements for `r = 0` and for some `r > 0`, and they are the elements
`⊕̄'(r', u')` of `exists_interfaceLift`. -/
example (x₀ : stdPair.X.Dec) (y₀ : stdPair.Y.Dec) (γ₀ : S1 → RN 2) (hγ₀ : γ₀ ∈ doubleCircle.cls) : ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ S, T₁ ≤ S → ∀ ε > 0,
    ∃ r ∈ Ioo 0 ε, ∃ y y' : YD stdPair doubleCircle isCutoff_stdCutoff,
      IsTransition stdCutoff isCutoff_stdCutoff hγ₀ x₀ y₀ x₀ y₀ (exampleTransData doubleCircle) (S + 1) S 0 ((0, (1, 1, 0, 0)), 0) y ∧
      IsTransition stdCutoff isCutoff_stdCutoff hγ₀ x₀ y₀ x₀ y₀ (exampleTransData doubleCircle) (S + 1) S 0 ((r, (1, 1, 0, 0)), 0) y' := by
  have hδ : ∀ m, doubleCircle.δ m < 2 * Real.pi := fun m => (exampleWeights_lt_one m).trans (by linarith [Real.pi_gt_three])
  obtain ⟨T₁, hT₁, key⟩ := exists_interfaceLift isCutoff_stdCutoff isCutoff_stdCutoff hγ₀ x₀ y₀ x₀ y₀ (exampleTransData doubleCircle) hδ
    (exampleTransData_smoothAt doubleCircle (z₀ := ((0, (1, 1, 0, 0)), 0)) rfl)
  refine ⟨T₁, hT₁, fun S hS ε hε => ?_⟩
  obtain ⟨O₁, hO₁, hz₁, -, -, -, -, hg⟩ := key S hS
  obtain ⟨h', -, hv⟩ := hg O₁ subset_rfl hO₁ (fun _ => 0) ((ScOperator.zeroOp _ _).isScSmooth (isScDomain_open hO₁))
  have hc : Continuous fun r : ℝ => (((r, (1, 1, 0, 0)), 0) : (rParSc doubleCircle) 0) := by
    change Continuous fun r : ℝ => (((r, (1, 1, 0, 0)), 0) : (ℝ × W4) × (WeightedOrbit.sc doubleCircle) 0)
    fun_prop
  obtain ⟨η, hη, hη'⟩ := Metric.isOpen_iff.1 (hO₁.preimage hc) 0 hz₁
  have hr : 0 < min (η / 2) (ε / 2) := by positivity
  refine ⟨min (η / 2) (ε / 2), ⟨hr, (min_le_right _ _).trans_lt (by linarith)⟩, _, _, (hv _ hz₁ le_rfl).2.1, (hv _ (hη' ?_) hr.le).2.1⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
  exact (min_le_left _ _).trans_lt (by linarith)

end Example

end SFT
