import SFT.Building.InterfaceTransition
import SFT.Orbit.GluingDomain

/-!
# The transition at one interface: both ends of the neck

Blueprint for the stable buildings, 12.2, in coordinates.  The old element is given by `r`, the parameters `P = (c^x, c^y, m, ϑ)` and
`h ∈ H^{3,δ}(D)`; on the neck, in the polar coordinates `(s, t)` of the lower disk, it is
`w(s, t) = (T s + c^x, γ(k t + m)) + β(s - R/2) h^x(s, t) + β(R/2 - s) h^y(s - R, t - ϑ)` (`neckVal`).  The inverse of the domain isomorphism is
`(s̃, t̃) ↦ (s̃, t̃) + L A^x(θ) + L U(θ, Z̃, c̃/Z̃)`, `L z = -z/2π`, and `c = c̃ exp(A^x + A^y)`; at the upper end, in the coordinates `(R - s, ϑ - t)`, it is
of the same form with `A^y` and `revU U (θ, Z, ζ) = -U(θ, ζ, Z)`.  The shifts below and above are `d₋`, `d₊`.

* `newR`, `newPar`: `r' = ρ₁(r, d₊ - d₋)`, i.e. `φ(r') = φ(r) + d₊ - d₋`, and
  `(c̃^x, c̃^y, m̃, ϑ̃) = (c^x + T Re L A^x - d₋, c^y - T Re L A^y - d₊, m + k Im L A^x, ϑ - Im L A^x - Im L A^y)`.
* `NeckRel`: these parameters at `r > 0`; `NeckRel.expProfile_newR`, `NeckRel.gluingConst_rel` (`c = c̃ exp(A^x + A^y)`), `NeckRel.endMap_rev`.
* **`exists_neckFamily`**: near a point with `r = 0` there are sc-smooth families `H₁`, `H₂` of functions on the cylinder which are the two
  components of `h̃` for `s̃ ≥ T₁` and `-s̃' ≥ T₁`.
* **`neckVal_transition`**: with these the new element is `(-d₋) ∗ (w ∘ φ⁻¹)` on the neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.General GWMemoir.Comp51

noncomputable section

namespace SFT

/-! ## 1. The new parameters -/

section Params

/-- `r' = ρ₁(r, d₊ - d₋)`: `φ(r') = φ(r) + d₊ - d₋` for `r > 0`. -/
def newR (r dm dp : ℝ) : ℝ := orbitRho 1 r (dp - dm)

/-- The new parameters `(c̃^x, c̃^y, m̃, ϑ̃)`; `u = L A^x`, `v = L A^y`. -/
def newPar (T : ℝ) (k : ℕ) (P : W4) (u v : ℝ × ℝ) (dm dp : ℝ) : W4 :=
  (P.1 + T * u.1 - dm, P.2.1 - T * v.1 - dp, P.2.2.1 + k * u.2, P.2.2.2 - u.2 - v.2)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The function `U` at the other end: `-U(w, ζ, Z)`. -/
def revU (U : W × (ℂ × ℂ) → ℂ) (z : W × (ℂ × ℂ)) : ℂ := -U (z.1, (z.2.2, z.2.1))

lemma expPolar_sub (p q : ℝ × ℝ) : expPolar (p.1 - q.1, p.2 - q.2) = expPolar p / expPolar q := by
  rw [expPolar, expPolar, expPolar, ← Complex.exp_sub]
  congr 1; push_cast; ring

variable {T : ℝ} {k : ℕ} {r dm dp : ℝ} {P : W4} {u v : ℝ × ℝ}

/-- The relation between the old and the new neck. -/
structure NeckRel (T : ℝ) (k : ℕ) (r dm dp : ℝ) (P : W4) (u v : ℝ × ℝ) : Prop where
  pos : 0 < r
  rho : (r, dp - dm) ∈ rhoDomain 1
  dom : (r, P.2.1 - P.1) ∈ rhoDomain T
  dom' : (newR r dm dp, (newPar T k P u v dm dp).2.1 - (newPar T k P u v dm dp).1) ∈ rhoDomain T

lemma NeckRel.newR_pos (h : NeckRel T k r dm dp P u v) : 0 < newR r dm dp := orbitRho_pos h.pos h.rho

/-- **`R' = R - Re L A^x - Re L A^y`.** -/
lemma NeckRel.length (hT : 0 < T) (h : NeckRel T k r dm dp P u v) :
    glLength (parGl T (newR r dm dp, newPar T k P u v dm dp)) = glLength (parGl T (r, P)) - u.1 - v.1 := by
  have h1 := mul_glLength_orbitGluing hT h.pos h.dom P.2.2.2
  have h2 := mul_glLength_orbitGluing hT h.newR_pos h.dom' (newPar T k P u v dm dp).2.2.2
  have h3 : expProfile (newR r dm dp) = expProfile r + (dp - dm) := by
    have := orbitRho_spec one_pos h.pos h.rho
    rwa [one_mul] at this
  rw [h3] at h2
  change T * glLength (parGl T (r, P)) = _ at h1
  change T * glLength (parGl T (newR r dm dp, newPar T k P u v dm dp)) = _ at h2
  refine mul_left_cancel₀ hT.ne' (h2.trans ?_)
  simp only [newPar]
  linear_combination -h1

lemma NeckRel.twist (h : NeckRel T k r dm dp P u v) : ∃ n : ℤ,
    glTwist (parGl T (newR r dm dp, newPar T k P u v dm dp)) = glTwist (parGl T (r, P)) - u.2 - v.2 + n := by
  obtain ⟨n, hn⟩ := glTwist_orbitGluing h.pos h.dom P.2.2.2
  obtain ⟨n', hn'⟩ := glTwist_orbitGluing h.newR_pos h.dom' (newPar T k P u v dm dp).2.2.2
  refine ⟨n' - n, ?_⟩
  change glTwist (parGl T (r, P)) = _ at hn
  change glTwist (parGl T (newR r dm dp, newPar T k P u v dm dp)) = _ at hn'
  rw [hn, hn']
  simp only [newPar]
  push_cast; ring

/-- `φ(r') = φ(r) + d₊ - d₋`. -/
lemma NeckRel.expProfile_newR (h : NeckRel T k r dm dp P u v) : expProfile (newR r dm dp) = expProfile r + (dp - dm) := by
  have := orbitRho_spec one_pos h.pos h.rho
  rwa [one_mul] at this

lemma NeckRel.ne (h : NeckRel T k r dm dp P u v) : parGl T (r, P) ≠ 0 := fun h' =>
  h.pos.ne' ((orbitGluing_eq_zero_iff h.dom _).1 h')

lemma NeckRel.ne' (h : NeckRel T k r dm dp P u v) : parGl T (newR r dm dp, newPar T k P u v dm dp) ≠ 0 := fun h' =>
  h.newR_pos.ne' ((orbitGluing_eq_zero_iff h.dom' _).1 h')

/-- **The relation of the gluing parameters**, `c = c̃ exp(A^x + A^y)` for `c = e^{-2π(R + iϑ)}`: this is the equation `zz' = c` of the node. -/
theorem NeckRel.gluingConst_rel (hT : 0 < T) {α α' : ℂ} (h : NeckRel T k r dm dp P (polL α) (polL α')) :
    gluingConst (parGl T (r, P)) =
      gluingConst (parGl T (newR r dm dp, newPar T k P (polL α) (polL α') dm dp)) * Complex.exp (α + α') := by
  obtain ⟨n, hn⟩ := h.twist
  have hl := h.length hT
  rw [gluingConst_eq h.ne, gluingConst_eq h.ne', Complex.exp_add, ← mul_assoc, ← expPolar_add_polL, ← expPolar_add_polL, hl, hn]
  have h1 : Function.Periodic (fun t => expPolar (glLength (parGl T (r, P)), t)) 1 := fun t => expPolar_add_one _ t
  refine Eq.trans ?_ (congrArg expPolar (Prod.ext ?_ ?_ :
    (glLength (parGl T (r, P)), glTwist (parGl T (r, P)) + ((n * 1 : ℝ))) = _))
  · exact ((h1.int_mul n) (glTwist (parGl T (r, P)))).symm
  · simp only [Prod.fst_add]; ring
  · simp only [Prod.snd_add]; ring

/-- **The map at the upper end**: in the coordinates `(R - s, ϑ - t)` the map `endMap A^x U` is `endMap A^y (revU U)`. -/
theorem NeckRel.endMap_rev (hT : 0 < T) {Ax Ay : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {w : W}
    (h : NeckRel T k r dm dp P (polL (Ax w)) (polL (Ay w))) (p : ℝ × ℝ) :
    ∃ n : ℤ, endMap Ay (revU U) w (parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp))
        (glLength (parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp)) - p.1,
          glTwist (parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp)) - p.2) =
      (glLength (parGl T (r, P)) - (endMap Ax U w (parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp)) p).1,
        glTwist (parGl T (r, P)) - (endMap Ax U w (parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp)) p).2 + n) := by
  obtain ⟨n, hn⟩ := h.twist
  have hl := h.length hT
  have hne := h.ne'
  set a' := parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp) with ha'
  have hz : expPolar p ≠ 0 := expPolar_ne_zero' p
  have hc : gluingConst a' ≠ 0 := fun h => hne (gluingConst_eq_zero_iff.1 h)
  have e1 : expPolar (glLength a' - p.1, glTwist a' - p.2) = gluingConst a' / expPolar p := by
    rw [gluingConst_eq hne]; exact expPolar_sub (glLength a', glTwist a') p
  have e2 : gluingConst a' / (gluingConst a' / expPolar p) = expPolar p := by field_simp
  refine ⟨n, ?_⟩
  rw [endMap, e1, e2, endMap, revU]
  simp only [map_neg]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_neg]; rw [hl]; ring
  · simp only [Prod.snd_add, Prod.snd_neg]; rw [hn]; ring

end Params

/-! ## 2. The element on the neck -/

section Neck

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The glued remainder `β(s - R/2) h^x(s, t) + β(R/2 - s) h^y(s - R, t - ϑ)`, for `1 ≤ s ≤ R - 1`. -/
def neckRem (β : ℝ → ℝ) (a : ℂ) (h : (orbitSc N δ h0 hmono) 0) (q : ℝ × ℝ) : Tgt N :=
  β (q.1 - glLength a / 2) • cylX h q + β (-(q.1 - glLength a / 2)) • cylY h (glLength a - q.1, glTwist a - q.2)

/-- **The element on the neck**: `(T s + c^x, γ(k t + m)) + ⊕_a(h)(s, t)`. -/
def neckVal (γ : ℝ → RN N) (T : ℝ) (k : ℕ) (β : ℝ → ℝ) (a : ℂ) (P : W4) (h : (orbitSc N δ h0 hmono) 0) (q : ℝ × ℝ) : Tgt N :=
  stdEnd γ T k P.1 P.2.2.1 q + neckRem β a h q

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {β β' : ℝ → ℝ} {γ : ℝ → RN N}
  {T : ℝ} {k : ℕ} {r dm dp : ℝ} {P : W4}

/-- The function `E` on the glued neck. -/
def neckE (γ : ℝ → RN N) (T : ℝ) (k : ℕ) (β : ℝ → ℝ) (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (a a' : ℂ) (P : W4)
    (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N :=
  neckVal γ T k β a P h (endMap A U w a' p) - stdEnd γ T k P.1 P.2.2.1 (p + polL (A w))

/-- `E` at the lower end. -/
lemma endDiff_eq_neckE (hβ : IsCutoff β) {M : ℕ} {A : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {w : W} {a a' : ℂ} (ha : a ≠ 0)
    {h : (orbitSc N δ h0 hmono) 0} {p : ℝ × ℝ} (hp : (endMap A U w a' p).1 ≤ glLength a / 2 + M) :
    endDiff γ T k β M A U w a a' P.1 P.2.2.1 (cylX h) (cylY h) p = neckE γ T k β A U w a a' P h p := by
  have e : ∀ y, 1 - β y = β (-y) := fun y => by have := hβ.symm y; linarith
  rw [endDiff, wideGlue_eq hβ ha hp, neckE, neckVal, neckRem, e]
  abel

lemma periodic_cyl {F : ℝ × ℝ → Tgt N} (h : ∀ s t, F (s, t + 1) = F (s, t)) (n : ℤ) (s t : ℝ) : F (s, t + n) = F (s, t) := by
  have h1 : Function.Periodic (fun t => F (s, t)) 1 := h s
  simpa using (h1.int_mul n) t

/-- The cylinder over the orbit at the upper end, in the coordinates `(R - s, ϑ - t)`: it is `(-φ(r)) ∗` the one at the lower end. -/
lemma stdEnd_rev (hper : ∀ t, γ (t + 1) = γ t) (hT : 0 < T) (hr : 0 < r) (hd : (r, P.2.1 - P.1) ∈ rhoDomain T) (n : ℤ) (q : ℝ × ℝ) :
    stdEnd γ (-T) (-(k : ℤ)) P.2.1 (P.2.2.1 + k * P.2.2.2) (glLength (parGl T (r, P)) - q.1, glTwist (parGl T (r, P)) - q.2 + n) =
      stdEnd γ T k P.1 P.2.2.1 q - (expProfile r, 0) := by
  have h1 := mul_glLength_orbitGluing hT hr hd P.2.2.2
  change T * glLength (parGl T (r, P)) = _ at h1
  obtain ⟨n', hn'⟩ := glTwist_orbitGluing hr hd P.2.2.2
  change glTwist (parGl T (r, P)) = _ at hn'
  refine Prod.ext ?_ ?_
  · simp only [stdEnd, Prod.fst_sub]; linear_combination -h1
  · simp only [stdEnd, Prod.snd_sub, sub_zero]
    rw [hn', ← periodic_int hper (-(k * (n' + n))) (((k : ℤ) : ℝ) * q.2 + P.2.2.1)]
    congr 1; push_cast; ring

/-- `E` at the upper end is the same function. -/
lemma endDiff_rev_eq_neckE (hβ : IsCutoff β) (hper : ∀ t, γ (t + 1) = γ t) (hT : 0 < T) {M : ℕ} {Ax Ay : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {w : W}
    (hrel : NeckRel T k r dm dp P (polL (Ax w)) (polL (Ay w))) {h : (orbitSc N δ h0 hmono) 0} {p : ℝ × ℝ} {a a' : ℂ}
    (ha : a = parGl T (r, P)) (ha' : a' = parGl T (newR r dm dp, newPar T k P (polL (Ax w)) (polL (Ay w)) dm dp))
    (hp : (endMap Ay (revU U) w a' (glLength a' - p.1, glTwist a' - p.2)).1 ≤ glLength a / 2 + M) :
    endDiff γ (-T) (-(k : ℤ)) β M Ay (revU U) w a a' P.2.1 (P.2.2.1 + k * P.2.2.2) (cylY h) (cylX h)
      (glLength a' - p.1, glTwist a' - p.2) = neckE γ T k β Ax U w a a' P h p := by
  have hne : a ≠ 0 := ha ▸ hrel.ne
  have e : ∀ y, 1 - β y = β (-y) := fun y => by have := hβ.symm y; linarith
  obtain ⟨n, hn⟩ := hrel.endMap_rev hT (U := U) p
  obtain ⟨n', hn'⟩ := hrel.twist
  have hl := hrel.length hT
  rw [← ha'] at hn hn' hl
  rw [endDiff, wideGlue_eq hβ hne hp, neckE, neckVal, neckRem, e, hn]
  have e1 : ((glLength a' - p.1, glTwist a' - p.2) : ℝ × ℝ) + polL (Ay w) =
      (glLength (parGl T (r, P)) - (p + polL (Ax w)).1, glTwist (parGl T (r, P)) - (p + polL (Ax w)).2 + n') := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]; rw [hl]; ring
    · simp only [Prod.snd_add]; rw [hn']; ring
  rw [e1, stdEnd_rev hper hT hrel.pos hrel.dom, stdEnd_rev hper hT hrel.pos hrel.dom, ← ha]
  set q := endMap Ax U w a' p
  simp only
  rw [periodic_cyl (cylY_per h) n, show glTwist a - (glTwist a - q.2 + n) = q.2 + ((-n : ℤ) : ℝ) by push_cast; ring,
    periodic_cyl (cylX_per h) (-n), sub_sub_cancel, show glLength a - q.1 - glLength a / 2 = -(q.1 - glLength a / 2) by ring, neg_neg]
  abel

/-- **The transition formula**: if the new remainders are `β'(s̃ - R'/2 - 2) E` and `β'(R'/2 - s̃ - 2) E`, then the new element is
`(-d₋) ∗ (w ∘ φ⁻¹)`. -/
theorem neckVal_transition (hβ' : IsCutoff β') {A : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {w : W} {a a' : ℂ} {v : ℝ × ℝ} {h : (orbitSc N δ h0 hmono) 0}
    {p : ℝ × ℝ} {v₁ v₂ : Tgt N} (h1 : v₁ = β' (p.1 - glLength a' / 2 - 2) • neckE γ T k β A U w a a' P h p)
    (h2 : v₂ = β' (glLength a' - p.1 - glLength a' / 2 - 2) • neckE γ T k β A U w a a' P h p) :
    stdEnd γ T k (newPar T k P (polL (A w)) v dm dp).1 (newPar T k P (polL (A w)) v dm dp).2.2.1 p +
        (β' (p.1 - glLength a' / 2) • v₁ + β' (-(p.1 - glLength a' / 2)) • v₂) =
      tShift (-dm) (neckVal γ T k β a P h (endMap A U w a' p)) := by
  rw [h1, h2, show glLength a' - p.1 - glLength a' / 2 - 2 = -(p.1 - glLength a' / 2) - 2 by ring, smul_smul, smul_smul,
    mul_comm (β' (p.1 - glLength a' / 2)), β2_mul hβ', mul_comm (β' (-(p.1 - glLength a' / 2))), β2_mul hβ', ← add_smul,
    add_comm (β' (p.1 - glLength a' / 2)), hβ'.symm, one_smul, neckE]
  generalize neckVal γ T k β a P h (endMap A U w a' p) = x
  refine Prod.ext ?_ ?_
  · simp only [stdEnd, newPar, tShift, Prod.fst_add, Prod.fst_sub]; ring
  · simp only [stdEnd, newPar, tShift, Prod.snd_add, Prod.snd_sub]
    rw [show ((k : ℤ) : ℝ) * p.2 + (P.2.2.1 + k * (polL (A w)).2) = ((k : ℤ) : ℝ) * (p.2 + (polL (A w)).2) + P.2.2.1 by push_cast; ring]
    abel

end Neck

/-! ## 3. The sc-smooth families at both ends -/

section Family

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}

/-- A smooth map on an open set after an sc-smooth map. -/
lemma isScSmooth_contDiffOn_comp {O : Set (X 0)} (hO : IsScDomain X O) {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] {f : X 0 → P}
    (hf : IsScSmooth (F := ScBanach.const P) O f) {V : Set P} (hV : IsOpen V) {g : P → P'} (hg : ContDiffOn ℝ ∞ g V) (hm : MapsTo f O V) :
    IsScSmooth (F := ScBanach.const P') O fun x => g (f x) := by
  have : FiniteDimensional ℝ ((ScBanach.const P') 0) := inferInstanceAs (FiniteDimensional ℝ P')
  exact IsScSmooth.comp hO (isScDomain_open (X := ScBanach.const P) hV) (isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const P')
    (isScDomain_open (X := ScBanach.const P) hV) hg) hf hm

lemma continuousAt_of_isScSmooth {O : Set (X 0)} (hO : IsOpen O) {x₀ : X 0} (hx₀ : x₀ ∈ O) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : X 0 → P} (hf : IsScSmooth (F := ScBanach.const P) O f) : ContinuousAt f x₀ :=
  (continuousOn_of_isScSmooth hf).continuousAt (hO.mem_nhds hx₀)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma contDiff_newPar (T : ℝ) (k : ℕ) {gx gy : W → ℂ} (hx : ContDiff ℝ ∞ gx) (hy : ContDiff ℝ ∞ gy) :
    ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => newPar T k q.1.1 (polL (gx q.1.2)) (polL (gy q.1.2)) q.2.1 q.2.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => polL (gx q.1.2) := polL.contDiff.comp (hx.comp (by fun_prop))
  have h2 : ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => polL (gy q.1.2) := polL.contDiff.comp (hy.comp (by fun_prop))
  have h3 := contDiff_fst.comp h1
  have h4 := contDiff_snd.comp h1
  have h5 := contDiff_fst.comp h2
  have h6 := contDiff_snd.comp h2
  simp only [newPar]
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_))
  · exact ((by fun_prop : ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => q.1.1.1).add (contDiff_const.mul h3)).sub (by fun_prop)
  · exact ((by fun_prop : ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => q.1.1.2.1).sub (contDiff_const.mul h5)).sub (by fun_prop)
  · exact (by fun_prop : ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => q.1.1.2.2.1).add (contDiff_const.mul h4)
  · exact ((by fun_prop : ContDiff ℝ ∞ fun q : (W4 × W) × ℝ × ℝ => q.1.1.2.2.2).sub h4).sub h6

variable (hδ : ∀ m, δ m < 2 * Real.pi) {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') {γ : ℝ → RN N}
  (hγ : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t) {T : ℝ} (hT : 0 < T) (k : ℕ) {O : Set (X 0)} (hO : IsOpen O) {x₀ : X 0} (hx₀ : x₀ ∈ O)

include hδ hβ hβ' hγ hper hT hO hx₀ in
/-- **The transition at one interface, in coordinates** (12.2 (i), (ii)).  Let `r`, `P`, `h`, `θ`, `d₋`, `d₊` be sc-smooth near `x₀`, `r(x₀) = 0`, and let
`A^x`, `A^y`, `U` be smooth near `θ(x₀)`, `(θ(x₀), 0)`, `U(w, 0) = 0`.  Then near `x₀` the new parameters `r'`, `P'` are sc-smooth, and there are
sc-smooth families `H₁`, `H₂` of continuous functions on the cylinder and a number `T₁` such that

* for `r > 0` the new element with the remainders `H₁(s̃, t̃)`, `H₂(-s̃', -t̃')` is `(-d₋) ∗ (w ∘ φ⁻¹)` for `T₁ ≤ s̃ ≤ R' - T₁`;
* for `r = 0` its two components are `(-d₋) ∗ (ũ^x ∘ φ⁻¹)` for `s̃ ≥ T₁` and `(-d₊) ∗ (ũ^y ∘ φ⁻¹)` for `-s̃' ≥ T₁`. -/
theorem exists_neckFamily {Ax Ay : W → ℂ} {U : W × (ℂ × ℂ) → ℂ} {r dm dp : X 0 → ℝ} {P : X 0 → W4} {h : X 0 → (orbitSc N δ h0 hmono) 0} {θ : X 0 → W}
    (hAx : ∀ᶠ w in 𝓝 (θ x₀), ContDiffAt ℝ ∞ Ax w) (hAy : ∀ᶠ w in 𝓝 (θ x₀), ContDiffAt ℝ ∞ Ay w)
    (hU : ∀ᶠ z in 𝓝 (θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) (hU0 : ∀ᶠ w in 𝓝 (θ x₀), U (w, 0) = 0)
    (hr : IsScSmooth (F := ScBanach.const ℝ) O r) (hP : IsScSmooth (F := ScBanach.const W4) O P) (hh : IsScSmooth O h)
    (hθ : IsScSmooth (F := ScBanach.const W) O θ) (hdm : IsScSmooth (F := ScBanach.const ℝ) O dm) (hdp : IsScSmooth (F := ScBanach.const ℝ) O dp)
    (hr0 : r x₀ = 0) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧
      IsScSmooth (F := ScBanach.const ℝ) O₁ (fun x => newR (r x) (dm x) (dp x)) ∧
      IsScSmooth (F := ScBanach.const W4) O₁ (fun x => newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)) ∧
      ∃ (T₁ : ℝ) (H₁ H₂ : X 0 → ℝ × ℝ → Tgt N), 1 ≤ T₁ ∧ IsScCyl δ h0 hmono 3 O₁ H₁ ∧ IsScCyl δ h0 hmono 3 O₁ H₂ ∧ ∀ x ∈ O₁,
        (Continuous (H₁ x) ∧ Continuous (H₂ x) ∧ (∀ s t, H₁ x (s, t + 1) = H₁ x (s, t)) ∧ ∀ s t, H₂ x (s, t + 1) = H₂ x (s, t)) ∧
        ((r x, P x) ∈ parOpen T ∧ (r x, dp x - dm x) ∈ rhoDomain 1 ∧ r x < 1 ∧ newR (r x) (dm x) (dp x) < 1 ∧
          (newR (r x) (dm x) (dp x), newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)) ∈ parOpen T) ∧
        (0 < r x → ∀ a a' : ℂ, ∀ P' : W4, a = parGl T (r x, P x) → P' = newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x) →
          a' = parGl T (newR (r x) (dm x) (dp x), P') → ∀ p : ℝ × ℝ, T₁ ≤ p.1 → p.1 ≤ glLength a' - T₁ →
            1 ≤ (endMap Ax U (θ x) a' p).1 ∧ (endMap Ax U (θ x) a' p).1 ≤ glLength a - 1 ∧
            stdEnd γ T k P'.1 P'.2.2.1 p + (β' (p.1 - glLength a' / 2) • H₁ x p +
              β' (-(p.1 - glLength a' / 2)) • H₂ x (glLength a' - p.1, glTwist a' - p.2)) =
                tShift (-dm x) (neckVal γ T k β a (P x) (h x) (endMap Ax U (θ x) a' p))) ∧
        (r x = 0 → ∀ P' : W4, P' = newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x) → ∀ p : ℝ × ℝ, T₁ ≤ p.1 →
          (1 ≤ (endMap Ax U (θ x) 0 p).1 ∧ stdEnd γ T k P'.1 P'.2.2.1 p + H₁ x p =
            tShift (-dm x) (stdEnd γ T k (P x).1 (P x).2.2.1 (endMap Ax U (θ x) 0 p) + cylX (h x) (endMap Ax U (θ x) 0 p))) ∧
          (1 ≤ (endMap Ay (revU U) (θ x) 0 p).1 ∧ stdEnd γ (-T) (-(k : ℤ)) P'.2.1 (P'.2.2.1 + k * P'.2.2.2) p + H₂ x p =
            tShift (-dp x) (stdEnd γ (-T) (-(k : ℤ)) (P x).2.1 ((P x).2.2.1 + k * (P x).2.2.2) (endMap Ay (revU U) (θ x) 0 p) +
              cylY (h x) (endMap Ay (revU U) (θ x) 0 p)))) := by
  -- the parameters near `x₀`
  obtain ⟨gx, hgx, hgxe⟩ := exists_contDiff_eventuallyEq hAx
  obtain ⟨gy, hgy, hgye⟩ := exists_contDiff_eventuallyEq hAy
  have hdO := isScDomain_open (X := X) hO
  have cr := continuousAt_of_isScSmooth hO hx₀ hr
  have cP := continuousAt_of_isScSmooth hO hx₀ hP
  have cθ := continuousAt_of_isScSmooth hO hx₀ hθ
  have cdm := continuousAt_of_isScSmooth hO hx₀ hdm
  have cdp := continuousAt_of_isScSmooth hO hx₀ hdp
  have zpar : ∀ q : W4, ((0 : ℝ), q) ∈ parOpen T := fun q => ⟨zero_mem_rhoDomain hT _, by simp⟩
  have e1 : ∀ᶠ x in 𝓝 x₀, (r x, dp x - dm x) ∈ rhoDomain 1 :=
    (cr.prodMk (cdp.sub cdm)).eventually ((isOpen_rhoDomain 1).mem_nhds (by beta_reduce; rw [hr0]; exact zero_mem_rhoDomain one_pos _))
  have e2 : ∀ᶠ x in 𝓝 x₀, (r x, P x) ∈ parOpen T :=
    (cr.prodMk cP).eventually ((isOpen_parOpen T).mem_nhds (by beta_reduce; rw [hr0]; exact zpar _))
  obtain ⟨O₂, hO₂s, hO₂, hx₂⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and (e1.and (e2.and
    ((cθ.eventually hgxe).and (cθ.eventually hgye)))))
  have hs₂ : O₂ ⊆ O := fun x hx => (hO₂s hx).1
  have hd₂ := isScDomain_open (X := X) hO₂
  have hr' : IsScSmooth (F := ScBanach.const ℝ) O₂ (fun x => newR (r x) (dm x) (dp x)) :=
    isScSmooth_contDiffOn_comp hd₂ (f := fun x => (r x, (dm x, dp x)))
      (isScSmooth_pairConst hd₂ (IsScSmooth.of_subset hd₂ hs₂ hr) (isScSmooth_pairConst hd₂ (IsScSmooth.of_subset hd₂ hs₂ hdm)
        (IsScSmooth.of_subset hd₂ hs₂ hdp))) (V := {q : ℝ × ℝ × ℝ | (q.1, q.2.2 - q.2.1) ∈ rhoDomain 1})
      ((isOpen_rhoDomain 1).preimage (by fun_prop)) (g := fun q => newR q.1 q.2.1 q.2.2)
      ((contDiffOn_orbitRho 1).comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.2 - q.2.1)).contDiffOn fun q hq => hq)
      fun x hx => (hO₂s hx).2.1
  have hP' : IsScSmooth (F := ScBanach.const W4) O₂ (fun x => newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)) := by
    refine IsScSmooth.congr hd₂ (fun x hx => ?_) (isScSmooth_contDiff_comp hd₂ (f := fun x => ((P x, θ x), (dm x, dp x)))
      (isScSmooth_pairConst hd₂ (isScSmooth_pairConst hd₂ (IsScSmooth.of_subset hd₂ hs₂ hP) (IsScSmooth.of_subset hd₂ hs₂ hθ))
        (isScSmooth_pairConst hd₂ (IsScSmooth.of_subset hd₂ hs₂ hdm) (IsScSmooth.of_subset hd₂ hs₂ hdp))) (contDiff_newPar T k hgx hgy))
    obtain ⟨-, -, -, f1, f2⟩ := hO₂s hx
    simp only [f1, f2]
  have cr' := continuousAt_of_isScSmooth hO₂ hx₂ hr'
  have cP' := continuousAt_of_isScSmooth hO₂ hx₂ hP'
  have hr0' : newR (r x₀) (dm x₀) (dp x₀) = 0 := by rw [hr0, newR, orbitRho_zero]
  have e3 : ∀ᶠ x in 𝓝 x₀, (newR (r x) (dm x) (dp x), newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)) ∈ parOpen T :=
    (cr'.prodMk cP').eventually ((isOpen_parOpen T).mem_nhds (by beta_reduce; rw [hr0']; exact zpar _))
  have e4 : ∀ᶠ x in 𝓝 x₀, r x < 1 := cr.eventually (gt_mem_nhds (by rw [hr0]; exact one_pos))
  have e5 : ∀ᶠ x in 𝓝 x₀, newR (r x) (dm x) (dp x) < 1 := cr'.eventually (gt_mem_nhds (by beta_reduce; rw [hr0']; exact one_pos))
  -- the gluing parameters
  obtain ⟨O₃, hO₃s, hO₃, hx₃⟩ := _root_.mem_nhds_iff.1 ((hO₂.eventually_mem hx₂).and (e3.and (e4.and e5)))
  have hs₃ : O₃ ⊆ O₂ := fun x hx => (hO₃s hx).1
  have hd₃ := isScDomain_open (X := X) hO₃
  have ha : IsScSmooth (F := ScBanach.const ℂ) O₃ fun x => parGl T (r x, P x) :=
    isScSmooth_contDiffOn_comp hd₃ (f := fun x => (r x, P x)) (isScSmooth_pairConst hd₃ (IsScSmooth.of_subset hd₃ (hs₃.trans hs₂) hr)
      (IsScSmooth.of_subset hd₃ (hs₃.trans hs₂) hP)) (isOpen_parOpen T) (contDiffOn_parGl T) fun x hx => (hO₂s (hs₃ hx)).2.2.1
  have ha' : IsScSmooth (F := ScBanach.const ℂ) O₃ fun x =>
      parGl T (newR (r x) (dm x) (dp x), newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)) :=
    isScSmooth_contDiffOn_comp hd₃ (f := fun x => (newR (r x) (dm x) (dp x), newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)))
      (isScSmooth_pairConst hd₃ (IsScSmooth.of_subset hd₃ hs₃ hr') (IsScSmooth.of_subset hd₃ hs₃ hP')) (isOpen_parOpen T) (contDiffOn_parGl T)
        fun x hx => (hO₃s hx).2.1
  have ca := continuousAt_of_isScSmooth hO₃ hx₃ ha
  have a0 : parGl T (r x₀, P x₀) = 0 := by rw [hr0]; exact orbitGluing_zero _ _ _
  have a0' : parGl T (newR (r x₀) (dm x₀) (dp x₀), newPar T k (P x₀) (polL (Ax (θ x₀))) (polL (Ay (θ x₀))) (dm x₀) (dp x₀)) = 0 := by
    rw [hr0']; exact orbitGluing_zero _ _ _
  have small : ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ‖parGl T (r x, P x)‖ < ε := fun ε hε =>
    ca.norm.eventually (gt_mem_nhds (by beta_reduce; rw [a0, norm_zero]; exact hε))
  -- the bound for the difference of the lengths
  set C : ℝ := |(polL (gx (θ x₀))).1 + (polL (gy (θ x₀))).1| + 1 with hC
  have cL : Continuous fun w => |(polL (gx w)).1 + (polL (gy w)).1| := by
    have h1 := hgx.continuous
    have h2 := hgy.continuous
    fun_prop
  have e6 : ∀ᶠ x in 𝓝 x₀, |(polL (gx (θ x))).1 + (polL (gy (θ x))).1| < C :=
    (cL.continuousAt.comp cθ).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨O₄, hO₄s, hO₄, hx₄⟩ := _root_.mem_nhds_iff.1 ((hO₃.eventually_mem hx₃).and ((small (1 / 2) (by norm_num)).and e6))
  have hs₄ : O₄ ⊆ O₃ := fun x hx => (hO₄s hx).1
  have hd₄ := isScDomain_open (X := X) hO₄
  have hsO : O₄ ⊆ O := hs₄.trans (hs₃.trans hs₂)
  have hh₄ := IsScSmooth.of_subset hd₄ hsO hh
  have hP₄ := IsScSmooth.of_subset hd₄ hsO hP
  -- the two ends
  have sw : Continuous fun z : W × (ℂ × ℂ) => (z.1, (z.2.2, z.2.1)) := by fun_prop
  have hUr : ∀ᶠ z in 𝓝 (θ x₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ (revU U) z :=
    ((sw.tendsto (θ x₀, 0)).eventually hU).mono fun z hz => (ContDiffAt.comp z hz (by fun_prop)).neg
  have hU0r : ∀ᶠ w in 𝓝 (θ x₀), revU U (w, 0) = 0 := hU0.mono fun w hw => neg_eq_zero.2 hw
  obtain ⟨Ox, hOx, hxx, hOxs, Mx, Tx, hTx, H₁, hH₁, hv₁⟩ := exists_endFamily (N := N) (h0 := h0) (hmono := hmono) hδ hβ hβ' hγ hper T k hO₄ hx₄
    (c := fun x => (P x).1) (m := fun x => (P x).2.2.1) (F₁ := fun x => cylX (h x)) (F₂ := fun x => cylY (h x))
    hAx hU hU0 (IsScSmooth.of_subset hd₄ hsO hθ) (IsScSmooth.of_subset hd₄ hs₄ ha) (IsScSmooth.of_subset hd₄ hs₄ ha')
    (isScSmooth_contDiff_comp hd₄ hP₄ (g := fun q : W4 => q.2.2.1) (by fun_prop)) (fun x hx => (hO₄s hx).2.1) a0' C (isScCyl_cylX hd₄ hh₄)
    (isScCyl_cylY hd₄ hh₄) (fun x _ => continuous_cylX _) (fun x _ => continuous_cylY _) (fun x _ => cylX_per _) (fun x _ => cylY_per _) 1
  obtain ⟨Oy, hOy, hxy, hOys, My, Ty, hTy, H₂, hH₂, hv₂⟩ := exists_endFamily (N := N) (h0 := h0) (hmono := hmono) hδ hβ hβ' hγ hper (-T) (-(k : ℤ)) hO₄ hx₄
    (c := fun x => (P x).2.1) (m := fun x => (P x).2.2.1 + k * (P x).2.2.2) (F₁ := fun x => cylY (h x)) (F₂ := fun x => cylX (h x))
    hAy hUr hU0r (IsScSmooth.of_subset hd₄ hsO hθ) (IsScSmooth.of_subset hd₄ hs₄ ha) (IsScSmooth.of_subset hd₄ hs₄ ha')
    (isScSmooth_contDiff_comp hd₄ hP₄ (g := fun q : W4 => q.2.2.1 + k * q.2.2.2) (by fun_prop)) (fun x hx => (hO₄s hx).2.1) a0' C (isScCyl_cylY hd₄ hh₄)
    (isScCyl_cylX hd₄ hh₄) (fun x _ => continuous_cylY _) (fun x _ => continuous_cylX _) (fun x _ => cylY_per _) (fun x _ => cylX_per _) 1
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hOx.eventually_mem hxx).and ((hOy.eventually_mem hxy).and
    (small (stepRad (Mx + My + 1)) (stepRad_pos _))))
  have hd₁ := isScDomain_open (X := X) hO₁
  have k₁ : O₁ ⊆ Ox := fun x hx => (hO₁s hx).1
  have k₂ : O₁ ⊆ Oy := fun x hx => (hO₁s hx).2.1
  have k₄ : O₁ ⊆ O₄ := k₁.trans hOxs
  refine ⟨O₁, hO₁, hx₁, k₄.trans hsO, IsScSmooth.of_subset hd₁ (k₄.trans (hs₄.trans hs₃)) hr',
    IsScSmooth.of_subset hd₁ (k₄.trans (hs₄.trans hs₃)) hP', max Tx Ty, H₁, H₂, hTx.trans (le_max_left _ _),
    hH₁.mono hd₁ k₁ (IsScSmooth.of_subset hd₁ k₁), hH₂.mono hd₁ k₂ (IsScSmooth.of_subset hd₁ k₂), fun x hx => ?_⟩
  obtain ⟨c1, c2, -, c4⟩ := hv₁ x (k₁ hx)
  obtain ⟨d1, d2, -, d4⟩ := hv₂ x (k₂ hx)
  obtain ⟨-, j1, j2, j3, j4⟩ := hO₂s (hs₃ (hs₄ (k₄ hx)))
  obtain ⟨-, i1, i2, i3⟩ := hO₃s (hs₄ (k₄ hx))
  refine ⟨⟨c1, d1, c2, d2⟩, ⟨j2, j1, i2, i3, i1⟩, fun hrx => ?_, fun hrx => ?_⟩
  · rintro a a' P' hae rfl hae' p hp1 hp2
    have hrel : NeckRel T k (r x) (dm x) (dp x) (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) := ⟨hrx, j1, j2.1, i1.1⟩
    have hne : a ≠ 0 := hae ▸ hrel.ne
    have hne' : a' ≠ 0 := hae' ▸ hrel.ne'
    have hl := hrel.length hT
    rw [← hae, ← hae'] at hl
    have hlC : glLength a' ≤ glLength a + C := by
      have h6 := (hO₄s (k₄ hx)).2.2
      rw [j3, j4] at h6
      have := (abs_lt.1 h6).1
      rw [hl]; linarith
    have hbig : (Mx : ℝ) + My + 1 < glLength a / 2 := lt_half_glLength hne (by rw [hae]; exact (hO₁s hx).2.2)
    have hMx : (0 : ℝ) ≤ Mx := Nat.cast_nonneg _
    have hMy : (0 : ℝ) ≤ My := Nat.cast_nonneg _
    have hpx := (le_max_left Tx Ty).trans hp1
    have hpy : Ty ≤ glLength a' - p.1 := by linarith [le_max_right Tx Ty]
    have x1 := c4 p hpx
    have y1 := d4 (glLength a' - p.1, glTwist a' - p.2) hpy
    simp only [← hae, ← hae'] at x1 y1
    obtain ⟨n, hn⟩ := hrel.endMap_rev hT (U := U) p
    rw [← hae, ← hae'] at hn
    -- both functions are given by `E`
    have E1 : H₁ x p = β' (p.1 - glLength a' / 2 - 2) • neckE γ T k β Ax U (θ x) a a' (P x) (h x) p := by
      rw [x1.2, endWt, if_neg hne']
      by_cases hc : p.1 ≤ glLength a' / 2 + 3
      · rw [← endDiff_eq_neckE hβ hne ((x1.1 fun _ => hc).2 hne' hlC)]
      · rw [cutoff_eq_zero hβ' (by linarith), zero_smul, zero_smul]
    have E2 : H₂ x (glLength a' - p.1, glTwist a' - p.2) =
        β' (glLength a' - p.1 - glLength a' / 2 - 2) • neckE γ T k β Ax U (θ x) a a' (P x) (h x) p := by
      rw [y1.2, endWt, if_neg hne']
      by_cases hc : glLength a' - p.1 ≤ glLength a' / 2 + 3
      · rw [← endDiff_rev_eq_neckE hβ hper hT hrel hae hae' ((y1.1 fun _ => hc).2 hne' hlC)]
      · rw [cutoff_eq_zero hβ' (by linarith), zero_smul, zero_smul]
    have B : 1 ≤ (endMap Ax U (θ x) a' p).1 ∧ (endMap Ax U (θ x) a' p).1 ≤ glLength a - 1 := by
      have hn1 := congrArg Prod.fst hn
      simp only at hn1
      by_cases hc : p.1 ≤ glLength a' / 2 + 3
      · obtain ⟨z1, z2⟩ := x1.1 fun _ => hc
        have z3 := z2 hne' hlC
        exact ⟨z1, by linarith⟩
      · obtain ⟨z1, z2⟩ := y1.1 fun _ => by linarith
        have z3 := z2 hne' hlC
        rw [hn1] at z1 z3
        exact ⟨by linarith, by linarith⟩
    exact ⟨B.1, B.2, neckVal_transition hβ' E1 E2⟩
  · rintro P' rfl p hp
    have z0 : parGl T (r x, P x) = 0 := by rw [hrx]; exact orbitGluing_zero _ _ _
    have z0' : parGl T (newR (r x) (dm x) (dp x), newPar T k (P x) (polL (Ax (θ x))) (polL (Ay (θ x))) (dm x) (dp x)) = 0 := by
      rw [hrx, newR, orbitRho_zero]; exact orbitGluing_zero _ _ _
    have x1 := c4 p ((le_max_left Tx Ty).trans hp)
    have y1 := d4 p ((le_max_right Tx Ty).trans hp)
    simp only [z0, z0'] at x1 y1
    refine ⟨⟨(x1.1 fun h' => absurd rfl h').1, ?_⟩, ⟨(y1.1 fun h' => absurd rfl h').1, ?_⟩⟩
    · rw [x1.2, endWt, if_pos rfl, one_smul, endDiff, wideGlue, if_pos rfl]
      generalize endMap Ax U (θ x) 0 p = q
      refine Prod.ext ?_ ?_
      · simp only [stdEnd, newPar, tShift, Prod.fst_add, Prod.fst_sub]; ring
      · simp only [stdEnd, newPar, tShift, Prod.snd_add, Prod.snd_sub]
        rw [show ((k : ℤ) : ℝ) * p.2 + ((P x).2.2.1 + k * (polL (Ax (θ x))).2) = ((k : ℤ) : ℝ) * (p.2 + (polL (Ax (θ x))).2) + (P x).2.2.1 by
          push_cast; ring]
        abel
    · rw [y1.2, endWt, if_pos rfl, one_smul, endDiff, wideGlue, if_pos rfl]
      generalize endMap Ay (revU U) (θ x) 0 p = q
      refine Prod.ext ?_ ?_
      · simp only [stdEnd, newPar, tShift, Prod.fst_add, Prod.fst_sub]; ring
      · simp only [stdEnd, newPar, tShift, Prod.snd_add, Prod.snd_sub]
        rw [show ((-(k : ℤ) : ℤ) : ℝ) * p.2 + ((P x).2.2.1 + k * (polL (Ax (θ x))).2 + k * ((P x).2.2.2 - (polL (Ax (θ x))).2 - (polL (Ay (θ x))).2)) =
          ((-(k : ℤ) : ℤ) : ℝ) * (p.2 + (polL (Ay (θ x))).2) + ((P x).2.2.1 + k * (P x).2.2.2) by push_cast; ring]
        abel

end Family

end SFT
