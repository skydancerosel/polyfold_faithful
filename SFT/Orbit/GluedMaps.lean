import SFT.Orbit.SmoothFamily

/-!
# Maps on the glued surfaces `Z_a`, `a ≠ 0`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 2 and Fact 3.29.

## The representation of the maps on `Z_a`

The surfaces `Z_a ⊆ D_x × D_y` vary with `a`.  A map `w : Z_a → ℝ × ℝᴺ` is represented by its extension by
zero to `D_x × D_y`, so that a pair `(a, w)` is an element of the fixed set
`𝔹_D × (D_x × D_y → ℝ × ℝᴺ)`, and two pairs are equal if and only if the parameters and the values agree.

* `glueFun β a u v`: the glued map of the source,
  `z ↦ β(s(z) - R/2) u(z) + β(-s'(z') - R/2) v(z')` on `Z_a`, `R = φ(|a|)`, for maps `u`, `v` on the punctured disks;
  `s(z)`, `s'(z')` are the first polar coordinates (`heightX`, `heightY`), which do not depend on a decoration.
* `MemH3 a w`: `w` is of class `H³` on `Z_a`: in the coordinates (B.11) of a representative of the angle of `a` it
  is a restriction to `[0,R] × S¹` of an element of `H³`; `memH3_iff`: the representative does not matter.
* **`GlSet N D hd`**: the set `Ẋ_D³(ℝ × ℝᴺ)` of the pairs `(a, w)`, `a ≠ 0`, `w ∈ H³(Z_a, ℝ × ℝᴺ)`.
* `gluSc hβ a`: the operator `(h^x, h^y) ↦ (β(s - R/2 - 2) ⊕_a(h), β(-s' - R/2 - 2) ⊕_a(h))` on `H^{3,δ}(D, ℝ × ℝᴺ)`;
  `valP_gluSc`, `valN_gluSc`: its values; `isScSmooth_gluSc_comp`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair
open SFT.Orbit (SobModel)

variable {N : ℕ} {D : DiskPair}

/-! ## 1. The glued surface in the coordinates of two decorations -/

section Surface

/-- `(s, t) ↦ (s - R, t - ϑ)`, for `s ≤ R`. -/
def lowPt (R : ℝ) (ϑ : S1) (p : HalfP) (h : p.1.1 ≤ R) : HalfN :=
  (⟨p.1.1 - R, mem_Iic.2 (sub_nonpos.2 h)⟩, p.2 - ϑ)

/-- `(s', t') ↦ (s' + R, t' + ϑ)`, for `-R ≤ s'`. -/
def upPt (R : ℝ) (ϑ : S1) (p : HalfN) (h : -R ≤ p.1.1) : HalfP :=
  (⟨p.1.1 + R, mem_Ici.2 (by linarith)⟩, p.2 + ϑ)

lemma upPt_le {R : ℝ} {ϑ : S1} {p : HalfN} (h : -R ≤ p.1.1) : (upPt R ϑ p h).1.1 ≤ R := by
  have : p.1.1 ≤ 0 := p.1.2
  change p.1.1 + R ≤ R
  linarith

lemma lowPt_upPt {R : ℝ} {ϑ : S1} {p : HalfN} (h : -R ≤ p.1.1) :
    lowPt R ϑ (upPt R ϑ p h) (upPt_le h) = p :=
  Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) (add_sub_cancel_right _ _)

/-- The point `(σ⁺_x̂(p), σ⁻_ŷ(p'))`. -/
def twoPt (x : D.X.Dec) (y : D.Y.Dec) (p : HalfP) (p' : HalfN) : D.X.Pt × D.Y.Pt :=
  ((sigmaP x p).1, (sigmaN y p').1)

/-- The first polar coordinate `s(z)` of the lower disk. -/
def heightX (z : D.X.Punct) : ℝ := ((sigmaP (Classical.arbitrary D.X.Dec)).symm z).1.1

/-- The first polar coordinate `s'(z')` of the upper disk. -/
def heightY (z : D.Y.Punct) : ℝ := ((sigmaN (Classical.arbitrary D.Y.Dec)).symm z).1.1

@[simp] lemma heightX_sigmaP (x : D.X.Dec) (p : HalfP) : heightX (sigmaP x p) = p.1.1 := by
  have h : sigmaP x p = sigmaP (Classical.arbitrary D.X.Dec)
      (turnP (-(x -ᵥ Classical.arbitrary D.X.Dec)) p) := by
    rw [← sigmaP_vadd, vsub_vadd]
  rw [heightX, h, Homeomorph.symm_apply_apply]; rfl

@[simp] lemma heightY_sigmaN (y : D.Y.Dec) (p : HalfN) : heightY (sigmaN y p) = p.1.1 := by
  have h : sigmaN y p = sigmaN (Classical.arbitrary D.Y.Dec)
      (turnN (y -ᵥ Classical.arbitrary D.Y.Dec) p) := by
    rw [← sigmaN_vadd, vsub_vadd]
  rw [heightY, h, Homeomorph.symm_apply_apply]; rfl

lemma ne_pt_of_mem_Z {a : D.GluePar} {z : D.X.Pt × D.Y.Pt} (h : z ∈ Z a) :
    z.1 ≠ D.X.pt ∧ z.2 ≠ D.Y.pt := by
  induction a using GluePar.ind with | h r α => exact ne_pt_of_mem_glued h.2

lemma gluePar_abs_lt (a : D.GluePar) : a.abs < 1 / 4 := by
  induction a using GluePar.ind with | h r α => exact r.2.2

lemma gluePar_abs_nonneg (a : D.GluePar) : 0 ≤ a.abs := by
  induction a using GluePar.ind with | h r α => exact r.2.1

lemma coord_ne_zero (x : D.X.Dec) (y : D.Y.Dec) {a : D.GluePar} (h : a.abs ≠ 0) :
    GluePar.coord x y a ≠ 0 := by
  rwa [← norm_ne_zero_iff, GluePar.norm_coord]

lemma glLength_coord (x : D.X.Dec) (y : D.Y.Dec) (a : D.GluePar) :
    glLength (GluePar.coord x y a) = expProfile a.abs := by rw [glLength, GluePar.norm_coord]

/-- The points `(σ⁺_x̂₀(s,t), σ⁻_ŷ₀(s - R, t - ϑ))`, `0 ≤ s ≤ R`, are the points of `Z_a`. -/
lemma mem_Z_iff_coord (x : D.X.Dec) (y : D.Y.Dec) {a : D.GluePar} (ha : a.abs ≠ 0)
    {z : D.X.Pt × D.Y.Pt} : z ∈ Z a ↔ ∃ (p : HalfP) (h : p.1.1 ≤ expProfile a.abs),
      z = twoPt x y p (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h) := by
  have key := fun p p' => mem_Z_iff_sh x y a (coord_ne_zero x y ha) p p'
  rw [glLength_coord] at key
  constructor
  · intro hz
    obtain ⟨h1, h2⟩ := ne_pt_of_mem_Z hz
    obtain ⟨p, hp⟩ := (sigmaP x).surjective ⟨z.1, h1⟩
    obtain ⟨p', hp'⟩ := (sigmaN y).surjective ⟨z.2, h2⟩
    have e : z = twoPt x y p p' := Prod.ext (congrArg Subtype.val hp).symm
      (congrArg Subtype.val hp').symm
    rw [e] at hz
    have h3 := Prod.ext_iff.1 ((key p p').1 hz)
    have h4 : p'.1.1 = p.1.1 - expProfile a.abs := h3.1
    have h5 : p'.2 = p.2 - (glTwist (GluePar.coord x y a) : S1) := h3.2
    have h6 : p.1.1 ≤ expProfile a.abs := by
      have : p'.1.1 ≤ 0 := p'.1.2
      linarith
    refine ⟨p, h6, ?_⟩
    rw [e]
    congr 1
    exact Prod.ext (Subtype.ext h4) h5
  · rintro ⟨p, h, rfl⟩
    exact (key p _).2 rfl

end Surface

/-! ## 2. The glued map -/

section Glue

open Classical in
/-- **The glued map** `z ↦ β(s(z) - R/2) u(z) + β(-s'(z') - R/2) v(z')` on `Z_a`, `R = φ(|a|)`, extended by zero. -/
def glueFun (β : ℝ → ℝ) (a : D.GluePar) (u : D.X.Punct → Tgt N) (v : D.Y.Punct → Tgt N)
    (z : D.X.Pt × D.Y.Pt) : Tgt N :=
  if h : z ∈ Z a then
    β (heightX ⟨z.1, (ne_pt_of_mem_Z h).1⟩ - expProfile a.abs / 2) • u ⟨z.1, (ne_pt_of_mem_Z h).1⟩ +
      β (-heightY ⟨z.2, (ne_pt_of_mem_Z h).2⟩ - expProfile a.abs / 2) •
        v ⟨z.2, (ne_pt_of_mem_Z h).2⟩
  else 0

lemma glueFun_of_notMem {β : ℝ → ℝ} {a : D.GluePar} {u : D.X.Punct → Tgt N}
    {v : D.Y.Punct → Tgt N} {z : D.X.Pt × D.Y.Pt} (h : z ∉ Z a) : glueFun β a u v z = 0 :=
  dif_neg h

/-- The glued map in the coordinates of `x̂₀`, `ŷ₀`. -/
lemma glueFun_twoPt (β : ℝ → ℝ) {a : D.GluePar} (ha : a.abs ≠ 0) (u : D.X.Punct → Tgt N)
    (v : D.Y.Punct → Tgt N) (x : D.X.Dec) (y : D.Y.Dec) (p : HalfP) (h : p.1.1 ≤ expProfile a.abs) :
    glueFun β a u v (twoPt x y p (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h)) =
      β (p.1.1 - expProfile a.abs / 2) • u (sigmaP x p) +
        β (-(p.1.1 - expProfile a.abs / 2)) •
          v (sigmaN y (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h)) := by
  rw [glueFun, dif_pos ((mem_Z_iff_coord x y ha).2 ⟨p, h, rfl⟩)]
  have h1 := heightX_sigmaP x p
  have h2 := heightY_sigmaN y (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h)
  simp only [twoPt, Subtype.coe_eta]
  rw [h1, h2]
  congr 3
  change -(p.1.1 - expProfile a.abs) - _ = _
  ring

/-- Two maps on `Z_a`, extended by zero, are equal if they agree in the coordinates of `x̂₀`, `ŷ₀`. -/
lemma ext_twoPt {a : D.GluePar} (ha : a.abs ≠ 0) {w w' : D.X.Pt × D.Y.Pt → Tgt N}
    (hw : ∀ z ∉ Z a, w z = 0) (hw' : ∀ z ∉ Z a, w' z = 0) (x : D.X.Dec) (y : D.Y.Dec)
    (h : ∀ (p : HalfP) (hp : p.1.1 ≤ expProfile a.abs),
      w (twoPt x y p (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p hp)) =
        w' (twoPt x y p (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p hp))) :
    w = w' := by
  funext z
  by_cases hz : z ∈ Z a
  · obtain ⟨p, hp, rfl⟩ := (mem_Z_iff_coord x y ha).1 hz
    exact h p hp
  · rw [hw z hz, hw' z hz]

end Glue

/-! ## 3. Maps of class `H³` on `Z_a` -/

section H3

variable {d : ℝ} (hd : 0 ≤ d)

/-- `w : Z_a → ℝ × ℝᴺ` is **of class `H³`**: for a representative `(x̂, ŷ)` of the angle of `a` the map
`(s,t) ↦ w(σ⁺_x̂(s,t), σ⁻_ŷ(s - R, t))` on `[0,R] × S¹` is the restriction of an element of `H³(ℝ × S¹)`.
As `[0,R]` is bounded the weight `d` is no condition on `w`; it is the weight `δ₀` in the applications. -/
def MemH3 (a : D.GluePar) (w : D.X.Pt × D.Y.Pt → Tgt N) : Prop :=
  ∃ (x : D.X.Dec) (y : D.Y.Dec) (α : a.abs ∈ Ico (0 : ℝ) (1 / 4)), a = GluePar.mk ⟨a.abs, α⟩ (ang x y) ∧
    ∃ W : Option (Fin N) → H 3 hd, ∀ (q : Zcyl (expProfile a.abs)) (i : Option (Fin N)),
      crd i (w (cylPt a.abs x y q)) = repC (by norm_num) (W i) (q.1.1, q.2)

/-- The parametrization (B.11) in the coordinates of `ŷ₀`. -/
lemma cylPt_eq_twoPt (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) (ϑ : S1) (q : Zcyl (expProfile r)) :
    cylPt r x ((-ϑ) +ᵥ y) q = twoPt x y (⟨q.1.1, mem_Ici.2 q.1.2.1⟩, q.2)
      (lowPt (expProfile r) ϑ (⟨q.1.1, mem_Ici.2 q.1.2.1⟩, q.2) q.1.2.2) := by
  refine Prod.ext rfl ?_
  change ((sigmaN ((-ϑ) +ᵥ y) _).1 : D.Y.Pt) = _
  rw [sigmaN_vadd]
  change ((sigmaN y _).1 : D.Y.Pt) = (sigmaN y _).1
  congr 2
  exact Prod.ext rfl (sub_eq_add_neg _ _).symm

/-- **The class `H³` in the coordinates of any two decorations** `x̂₀`, `ŷ₀`. -/
theorem memH3_iff (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {a : D.GluePar} (ha : a.abs ≠ 0)
    {w : D.X.Pt × D.Y.Pt → Tgt N} : MemH3 hd a w ↔ ∃ W : Option (Fin N) → H 3 hd,
      ∀ (p : HalfP) (h : p.1.1 ≤ expProfile a.abs) (i : Option (Fin N)),
        crd i (w (twoPt x₀ y₀ p
          (lowPt (expProfile a.abs) (glTwist (GluePar.coord x₀ y₀ a) : S1) p h))) =
            repC (by norm_num) (W i) (p.1.1, p.2) := by
  have hα : 0 ≤ ‖GluePar.coord x₀ y₀ a‖ ∧ ‖GluePar.coord x₀ y₀ a‖ < 1 / 4 := by
    rw [GluePar.norm_coord]; exact ⟨gluePar_abs_nonneg a, gluePar_abs_lt a⟩
  set ϑ : S1 := (glTwist (GluePar.coord x₀ y₀ a) : S1)
  have h0 := mk_eq_of_coord x₀ y₀ a hα
  have h0' : a = GluePar.mk ⟨a.abs, gluePar_abs_nonneg a, gluePar_abs_lt a⟩ (ang x₀ ((-ϑ) +ᵥ y₀)) := by
    refine h0.trans (GluePar.mk_eq_mk.2 ⟨Subtype.ext (GluePar.norm_coord x₀ y₀ a), Or.inr rfl⟩)
  constructor
  · rintro ⟨x, y, α, hxy, W, hW⟩
    have h1 := (GluePar.mk_eq_mk.1 (h0'.symm.trans hxy)).2.resolve_left ha
    obtain ⟨θ, rfl, rfl⟩ := ang_eq_iff.1 h1
    obtain ⟨c, rfl⟩ := coeCircle_surj θ
    refine ⟨fun i => shH 0 (-c) (W i), fun p h i => ?_⟩
    have h2 := hW (⟨p.1.1, p.1.2, h⟩, p.2 + (c : S1)) i
    rw [repC_shH', sub_zero]
    simp only [AddCircle.coe_neg, sub_neg_eq_add]
    rw [← h2]
    congr 2
    refine Prod.ext ?_ ?_
    · change ((sigmaP x₀ p).1 : D.X.Pt) = (sigmaP ((c : S1) +ᵥ x₀) _).1
      rw [sigmaP_vadd]
      congr 2
      exact Prod.ext rfl (by simp)
    · change ((sigmaN y₀ _).1 : D.Y.Pt) = (sigmaN ((-(c : S1)) +ᵥ ((-ϑ) +ᵥ y₀)) _).1
      rw [sigmaN_vadd, sigmaN_vadd]
      congr 2
      refine Prod.ext rfl ?_
      change p.2 - ϑ = p.2 + (c : S1) + -(c : S1) + -ϑ
      abel
  · rintro ⟨W, hW⟩
    refine ⟨x₀, (-ϑ) +ᵥ y₀, ⟨gluePar_abs_nonneg a, gluePar_abs_lt a⟩, h0', W, fun q i => ?_⟩
    rw [cylPt_eq_twoPt]
    exact hW (⟨q.1.1, mem_Ici.2 q.1.2.1⟩, q.2) q.1.2.2 i

variable (D N) in
/-- **The set `Ẋ_D³(ℝ × ℝᴺ)`** of the pairs `(a, w)` with `a ∈ 𝔹_D ∖ {0}` and `w ∈ H³(Z_a, ℝ × ℝᴺ)`. -/
def GlSet : Type :=
  {p : D.GluePar × (D.X.Pt × D.Y.Pt → Tgt N) //
    p.1.abs ≠ 0 ∧ (∀ z ∉ Z p.1, p.2 z = 0) ∧ MemH3 hd p.1 p.2}

end H3

/-! ## 4. The operator `β_{-2} · ⊕_a` on `H^{3,δ}(D, ℝ × ℝᴺ)` -/

section Op

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (N δ h0 hmono) in
/-- `(h^x_i, h^y_i)_i ↦ ((h^x_i)_i, (h^y_i)_i)`. -/
def unswapSc : ScOperator (orbitSc N δ h0 hmono) (pairSc 3 δ h0 hmono (Option (Fin N))) :=
  pairOp (piOp fun i => (fstSc _ _).comp (projOp _ i)) (piOp fun i => (sndSc _ _).comp (projOp _ i))

lemma unswapSc_swapSc (m : ℕ) (x : (pairSc 3 δ h0 hmono (Option (Fin N))) m) :
    unswapSc N δ h0 hmono m (swapSc N δ h0 hmono m x) = x := rfl

lemma swapSc_unswapSc (m : ℕ) (x : (orbitSc N δ h0 hmono) m) :
    swapSc N δ h0 hmono m (unswapSc N δ h0 hmono m x) = x := rfl

variable (N δ h0 hmono) in
/-- **`h ↦ β_{-2} · ⊕_a(h)`** on `H^{3,δ}(D, ℝ × ℝᴺ)`: the pair of the maps `β(s - R/2 - 2) ⊕_a(h)` on the lower and
`β(-s' - R/2 - 2) ⊕_a(h)` on the upper half-cylinder.  This is `𝑓 ∘ ⊕` for the nodal gluing. -/
def gluSc (a : ℂ) : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) :=
  (swapSc N δ h0 hmono).comp
    ((gluCut 3 δ h0 hmono hβ (Option (Fin N)) a).comp (unswapSc N δ h0 hmono))

theorem isScFam_gluSc (n : ℕ) : IsScFam n ℂ (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono)
    (Metric.ball 0 (stepRad 3)) (gluSc N δ h0 hmono hβ) :=
  (isScFam_gluCut hβ n).sandwich _ _

/-- For sc-smooth `α` with values in `|a| < 1/4` and `h`, `x ↦ β_{-2} · ⊕_{α(x)}(h(x))` is sc-smooth. -/
theorem isScSmooth_gluSc_comp {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U)
    {α : E 0 → ℂ} {h : E 0 → (orbitSc N δ h0 hmono) 0}
    (hα : IsScSmooth (E := E) (F := ScBanach.const ℂ) U α)
    (hh : IsScSmooth (E := E) (F := orbitSc N δ h0 hmono) U h) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4) :
    IsScSmooth (E := E) (F := orbitSc N δ h0 hmono) U (fun x => gluSc N δ h0 hmono hβ (α x) 0 (h x)) :=
  isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_gluSc hβ n) hα hh fun x hx =>
    ball_quarter_subset (by norm_num) (by simpa using hαB x hx)

theorem gluSc_idem {a : ℂ} (ha : ‖a‖ < 1 / 4) (x : (orbitSc N δ h0 hmono) 0) :
    gluSc N δ h0 hmono hβ a 0 (gluSc N δ h0 hmono hβ a 0 x) = gluSc N δ h0 hmono hβ a 0 x :=
  congrArg (swapSc N δ h0 hmono 0) (gluCut_idem hβ
    (by simpa using ball_quarter_subset (N := 3) (by norm_num) (by simpa using ha : a ∈ Metric.ball 0 (1/4)))
    0 (unswapSc N δ h0 hmono 0 x))

/-- Elements of `H^{3,δ}(D, ℝ × ℝᴺ)` have representatives on the full cylinder. -/
lemma exists_reps (w : (orbitSc N δ h0 hmono) 0) :
    ∃ u v : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0),
      w = swapSc N δ h0 hmono 0 (pairMk 0 u v) := by
  obtain ⟨u, v, h⟩ := pairMk_surjective (ℓ := 3) (h0 := h0) (hmono := hmono) 0 (unswapSc N δ h0 hmono 0 w)
  exact ⟨u, v, congrArg (swapSc N δ h0 hmono 0) h⟩

lemma valP_mk (u v : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (p : HalfP)
    (i : Option (Fin N)) : crd i (valP (swapSc N δ h0 hmono 0 (pairMk 0 u v)) p) =
      repC (two_le_three_add 0) (u i) (p.1.1, p.2) :=
  (crd_ofCrd _ i).trans (congrFun (fnC_π (modP δ h0 hmono) halfPos (m := 0) (two_le_three_add 0) (u i)) p)

lemma valN_mk (u v : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (p : HalfN)
    (i : Option (Fin N)) : crd i (valN (swapSc N δ h0 hmono 0 (pairMk 0 u v)) p) =
      repC (two_le_three_add 0) (v i) (p.1.1, p.2) :=
  (crd_ofCrd _ i).trans (congrFun (fnC_π (modN δ h0 hmono) halfNeg (m := 0) (two_le_three_add 0) (v i)) p)

/-- `(β(s - R/2 - 2) W, β(-s' - R/2 - 2) W(s' + R, t' + ϑ))`, `R = φ(|a|)`. -/
def cutPair (a : ℂ) (W : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) :
    (orbitSc N δ h0 hmono) 0 :=
  swapSc N δ h0 hmono 0 (pairMk 0
    (fun i => mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (3 + 0)) (W i))
    (fun i => mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (3 + 0))
      (shH (-glLength a) (-glTwist a) (W i))))

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4)

include ha0 ha in
lemma three_lt_half : 3 < glLength a / 2 :=
  lt_half_glLength ha0
    (by simpa using ball_quarter_subset (N := 3) (by norm_num) (by simpa using ha : a ∈ Metric.ball 0 (1/4)))

include ha0 ha in
lemma gluSc_eq_cutPair (u v : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) :
    gluSc N δ h0 hmono hβ a 0 (swapSc N δ h0 hmono 0 (pairMk 0 u v)) =
      cutPair hβ a fun i => plusRep hβ (glLength a) (glTwist a) (u i) (v i) :=
  congrArg (swapSc N δ h0 hmono 0) (gluCut_mk hβ ha0
    (by simpa using ball_quarter_subset (N := 3) (by norm_num) (by simpa using ha : a ∈ Metric.ball 0 (1/4)))
    0 u v)

variable {W : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)}
  {g : ∀ p : HalfP, p.1.1 ≤ glLength a → Tgt N}
  (hg : ∀ p h i, crd i (g p h) = repC (two_le_three_add 0) (W i) (p.1.1, p.2))

include ha0 ha hg in
/-- The values of `cutPair` on the lower half-cylinder: `β(s - R/2 - 2) g` for `s ≤ R`, and `0` for `s > R`. -/
lemma valP_cutPair (p : HalfP) :
    valP (cutPair (h0 := h0) (hmono := hmono) hβ a W) p =
    if h : p.1.1 ≤ glLength a then β (p.1.1 - glLength a / 2 - 2) • g p h else 0 := by
  have h3 := three_lt_half ha0 ha
  refine crd_ext fun i => ?_
  rw [cutPair, valP_mk, repC_mulHL]
  split_ifs with h
  · rw [crd_smul, hg]
  · rw [crd_zero]
    exact mul_eq_zero_of_left (hβ.zero_of_ge (by push Not at h; linarith)) _

include ha0 ha hg in
/-- The values of `cutPair` on the upper half-cylinder. -/
lemma valN_cutPair (p : HalfN) :
    valN (cutPair (h0 := h0) (hmono := hmono) hβ a W) p =
    if h : -glLength a ≤ p.1.1 then β (-p.1.1 - glLength a / 2 - 2) •
      g (upPt (glLength a) (glTwist a : S1) p h) (upPt_le h) else 0 := by
  have h3 := three_lt_half ha0 ha
  refine crd_ext fun i => ?_
  rw [cutPair, valN_mk, repC_mulHL, repC_shH']
  split_ifs with h
  · rw [crd_smul, hg]
    simp only [upPt, AddCircle.coe_neg, sub_neg_eq_add]
  · rw [crd_zero]
    exact mul_eq_zero_of_left (hβ.zero_of_ge (by push Not at h; linarith)) _

end Op

end SFT
