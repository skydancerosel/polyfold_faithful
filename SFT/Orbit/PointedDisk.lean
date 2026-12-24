import GWMemoir.Gluing
import SFT.Orbit.CircleSmooth

/-!
# Disks with an interior point, decorations and holomorphic polar coordinates

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B.1.

`S¹ = ℝ/ℤ`, `𝔻 ⊂ ℂ` is the closed unit disc (`Disc`), and `e^{2πiθ}` is `cis θ`.

* **`PointedDisk`**: a compact disk-like Riemann surface `D_x` with smooth boundary and an interior
  point `x`.  All constructions of Appendix B.1 see `(D_x, x)` only through its biholomorphic maps
  onto `(𝔻, 0)` and their differentials at `x`.  So the structure records the compact space, the
  point, the complex tangent space `T_xD_x`, the set `unif` of the biholomorphic maps
  `(D_x, x) → (𝔻, 0)`, and their differentials at `x`, with the two facts which characterize this
  set: it is one orbit of the rotations of `𝔻`, and the differential of `e^{2πiθ}h` is
  `e^{2πiθ}` times that of `h`.  In `SFT.Orbit.DiskSurface` these data are constructed, and the
  facts are proved, for every such disk in a Riemann surface.
* **Decorations** (`Dec`): the oriented real lines of `T_xD_x`, with the action
  `θ ∗ x̂ = e^{2πiθ}x̂` of `S¹` (B.1), written `θ +ᵥ x̂`; it is free and transitive (`AddTorsor`).
* `existsUnique_unif`: a decoration `x̂` belongs to a unique biholomorphic map
  `h_x̂ : (D_x, x) → (𝔻, 0)` which maps `x̂` to the positive real line; this map is `D.h x̂`.
* `coe_h_vadd`: `h_{θ∗x̂} = e^{-2πiθ}h_x̂`.  The text has `h_x̂ ∘ R_θ = h_{e^{2πiθ}x̂} = e^{2πiθ}h_x̂` in
  (B.9); the equality of the two outer terms holds, the middle term does not hold as we read it
  and is `h_{e^{-2πiθ}x̂}`, which is also what the proof of Proposition 3.4 uses.
* `sigmaP x̂`, `sigmaN x̂`: **positive and negative holomorphic polar coordinates**
  `σ⁺_x̂(s,t) = h_x̂⁻¹(e^{-2π(s+it)})`, `σ⁻_x̂(s',t') = h_x̂⁻¹(e^{2π(s'+it')})`, homeomorphisms from
  `ℝ^± × S¹` onto `D_x ∖ {x}`, and their behaviour under rotations of the decoration
  (`sigmaP_vadd`, `sigmaN_vadd`).
* `D.Aut`: the group of the biholomorphic maps `(D_x, x) → (D_x, x)`; it consists of the rotations
  `R_θ` (`rotEquiv : S¹ ≃ D.Aut`), `T R_θ` acts on decorations by `θ` (`rot_smul`), and
  `σ^±_{Tg·x̂} = g ∘ σ^±_x̂` (`sigmaP_smul`, `sigmaN_smul`).
-/

set_option autoImplicit false

open Set Function Filter Topology
open GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. Rotations of the closed unit disc -/

/-- `e^{2πiθ}`, for `θ ∈ S¹ = ℝ/ℤ`. -/
def cis (θ : S1) : ℂ := (AddCircle.toCircle θ : ℂ)

@[simp] lemma norm_cis (θ : S1) : ‖cis θ‖ = 1 := Circle.norm_coe _

lemma cis_ne_zero (θ : S1) : cis θ ≠ 0 := Circle.coe_ne_zero _

lemma cis_add (θ θ' : S1) : cis (θ + θ') = cis θ * cis θ' := by
  simp [cis, AddCircle.toCircle_add]

@[simp] lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_neg_mul (θ : S1) : cis (-θ) * cis θ = 1 := by rw [← cis_add]; simp

lemma cis_mul_neg (θ : S1) : cis θ * cis (-θ) = 1 := by rw [← cis_add]; simp

lemma cis_injective : Injective cis := fun _ _ h =>
  AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

lemma cis_coe (t : ℝ) : cis (t : S1) = Complex.exp (2 * Real.pi * t * Complex.I) := by
  simp [cis, AddCircle.toCircle_apply_mk]

lemma continuous_cis : Continuous cis := continuous_subtype_val.comp AddCircle.continuous_toCircle

/-- Every unit complex number is `e^{2πiθ}` for some `θ`. -/
lemma exists_cis {w : ℂ} (hw : ‖w‖ = 1) : ∃ θ, cis θ = w := by
  let W : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  refine ⟨(AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm W, ?_⟩
  rw [cis, ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]

/-- The closed unit disc `𝔻 ⊂ ℂ`. -/
abbrev Disc := Metric.closedBall (0 : ℂ) 1

lemma norm_disc_le (z : Disc) : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2

/-- The point `0 ∈ 𝔻`. -/
def Disc.zero : Disc := ⟨0, by simp⟩

@[simp] lemma Disc.coe_zero : (Disc.zero : ℂ) = 0 := rfl

/-- The rotation `z ↦ e^{2πiθ}z` of `𝔻`. -/
def rotD (θ : S1) : Disc ≃ₜ Disc where
  toFun z := ⟨cis θ * z, by simpa using norm_disc_le z⟩
  invFun z := ⟨cis (-θ) * z, by simpa using norm_disc_le z⟩
  left_inv z := Subtype.ext (by
    change cis (-θ) * (cis θ * z) = z
    rw [← mul_assoc, cis_neg_mul, one_mul])
  right_inv z := Subtype.ext (by
    change cis θ * (cis (-θ) * z) = z
    rw [← mul_assoc, cis_mul_neg, one_mul])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma coe_rotD (θ : S1) (z : Disc) : (rotD θ z : ℂ) = cis θ * z := rfl

lemma rotD_add (θ θ' : S1) : rotD (θ + θ') = (rotD θ).trans (rotD θ') :=
  Homeomorph.ext fun z => Subtype.ext (by
    simp only [coe_rotD, Homeomorph.trans_apply]; rw [cis_add]; ring)

@[simp] lemma rotD_zero : rotD 0 = Homeomorph.refl Disc :=
  Homeomorph.ext fun z => Subtype.ext (by simp)

/-! ## 2. Polar coordinates on `𝔻 ∖ {0}` -/

/-- `𝔻 ∖ {0}`. -/
abbrev PDisc := {z : Disc // (z : ℂ) ≠ 0}

lemma norm_expPolar (s : ℝ) (t : S1) :
    ‖(Real.exp (-(2 * Real.pi * s)) : ℂ) * cis (-t)‖ = Real.exp (-(2 * Real.pi * s)) := by
  rw [norm_mul, norm_cis, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- The inverse of `e^{2πi·}` on unit complex numbers. -/
def argC : Circle ≃ₜ S1 := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm

lemma cis_argC (w : Circle) : cis (argC w) = w := by
  rw [cis, ← AddCircle.homeomorphCircle_apply one_ne_zero, argC, Homeomorph.apply_symm_apply]

/-- `z/|z|`. -/
def unitC (z : PDisc) : Circle :=
  ⟨(z.1 : ℂ) / ‖(z.1 : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩

/-- **The standard polar coordinates** `(s,t) ↦ e^{-2π(s+it)}`, a homeomorphism from `ℝ⁺ × S¹` onto
`𝔻 ∖ {0}`. -/
def polarD : HalfP ≃ₜ PDisc where
  toFun p := ⟨⟨(Real.exp (-(2 * Real.pi * p.1.1)) : ℂ) * cis (-p.2), by
      rw [mem_closedBall_zero_iff, norm_expPolar]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.two_pi_pos.le p.1.2))⟩,
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (cis_ne_zero _)⟩
  invFun z := (⟨-Real.log ‖(z.1 : ℂ)‖ / (2 * Real.pi), by
      exact div_nonneg (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (norm_disc_le z.1)))
        Real.two_pi_pos.le⟩, -argC (unitC z))
  left_inv p := by
    have hn := norm_expPolar p.1.1 p.2
    refine Prod.ext (Subtype.ext ?_) ?_
    · change -Real.log ‖(Real.exp (-(2 * Real.pi * p.1.1)) : ℂ) * cis (-p.2)‖ / (2 * Real.pi) = _
      rw [hn, Real.log_exp]
      field_simp
    · refine neg_eq_iff_eq_neg.2 (cis_injective ?_)
      rw [cis_argC]
      change ((Real.exp (-(2 * Real.pi * p.1.1)) : ℂ) * cis (-p.2)) /
        (‖(Real.exp (-(2 * Real.pi * p.1.1)) : ℂ) * cis (-p.2)‖ : ℝ) = _
      rw [hn]
      push_cast
      rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  right_inv z := by
    refine Subtype.ext (Subtype.ext ?_)
    have hz : ‖(z.1 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.2
    change (Real.exp (-(2 * Real.pi * (-Real.log ‖(z.1 : ℂ)‖ / (2 * Real.pi)))) : ℂ) *
      cis (- -argC (unitC z)) = _
    rw [neg_neg, cis_argC]
    have : -(2 * Real.pi * (-Real.log ‖(z.1 : ℂ)‖ / (2 * Real.pi))) = Real.log ‖(z.1 : ℂ)‖ := by
      field_simp
    rw [this, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hz.symm)]
    change (‖(z.1 : ℂ)‖ : ℂ) * ((z.1 : ℂ) / ‖(z.1 : ℂ)‖) = _
    rw [mul_div_cancel₀]
    exact_mod_cast hz
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.mul ?_ (continuous_cis.comp continuous_snd.neg)
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (argC.continuous.comp ?_).neg
    · refine ((Continuous.log (by fun_prop) fun z => norm_ne_zero_iff.2 z.2).neg).div_const _
    · refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) _
      exact_mod_cast norm_ne_zero_iff.2 z.2

lemma coe_polarD (p : HalfP) :
    ((polarD p).1 : ℂ) = (Real.exp (-(2 * Real.pi * p.1.1)) : ℂ) * cis (-p.2) := rfl

/-- `polarD (s,t) = e^{-2π(s+it)}` for real `t`. -/
lemma coe_polarD_coe (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    ((polarD (⟨s, hs⟩, (t : S1))).1 : ℂ) =
      Complex.exp (-(2 * Real.pi * (s + t * Complex.I))) := by
  rw [coe_polarD, ← AddCircle.coe_neg, cis_coe, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `(s',t') ↦ (-s',-t')`, from `ℝ⁻ × S¹` to `ℝ⁺ × S¹`. -/
def flipNP : HalfN ≃ₜ HalfP where
  toFun p := (⟨-p.1.1, mem_Ici.2 (neg_nonneg.2 p.1.2)⟩, -p.2)
  invFun p := (⟨-p.1.1, mem_Iic.2 (neg_nonpos.2 p.1.2)⟩, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := ((by fun_prop : Continuous fun p : HalfN => -p.1.1).subtype_mk _).prodMk
    continuous_snd.neg
  continuous_invFun := ((by fun_prop : Continuous fun p : HalfP => -p.1.1).subtype_mk _).prodMk
    continuous_snd.neg

/-- The translation `(s,t) ↦ (s, t + τ)` of `ℝ⁺ × S¹`. -/
def turnP (τ : S1) (p : HalfP) : HalfP := (p.1, p.2 + τ)

/-- The translation `(s',t') ↦ (s', t' + τ)` of `ℝ⁻ × S¹`. -/
def turnN (τ : S1) (p : HalfN) : HalfN := (p.1, p.2 + τ)

@[simp] lemma turnP_fst (τ : S1) (p : HalfP) : (turnP τ p).1 = p.1 := rfl
@[simp] lemma turnP_snd (τ : S1) (p : HalfP) : (turnP τ p).2 = p.2 + τ := rfl
@[simp] lemma turnN_fst (τ : S1) (p : HalfN) : (turnN τ p).1 = p.1 := rfl
@[simp] lemma turnN_snd (τ : S1) (p : HalfN) : (turnN τ p).2 = p.2 + τ := rfl

lemma polarD_turnP (τ : S1) (p : HalfP) :
    ((polarD (turnP τ p)).1 : ℂ) = cis (-τ) * ((polarD p).1 : ℂ) := by
  rw [coe_polarD, coe_polarD]
  simp only [turnP_fst, turnP_snd]
  rw [neg_add, cis_add]; ring

/-! ## 3. Disks with an interior point -/

/-- **A compact disk-like Riemann surface `D_x` with smooth boundary and interior point `x`**
(Appendix B.1), recorded by its biholomorphic maps onto `(𝔻, 0)` and their differentials at `x`;
see the header of the file and `SFT.Orbit.DiskSurface`. -/
structure PointedDisk where
  /-- The points of the disk `D_x`. -/
  Pt : Type
  [top : TopologicalSpace Pt]
  /-- The interior point `x`. -/
  pt : Pt
  /-- The complex tangent space `T_xD_x`. -/
  Tan : Type
  [addCommGroup : AddCommGroup Tan]
  [module : Module ℂ Tan]
  /-- The biholomorphic maps `(D_x, x) → (𝔻, 0)`. -/
  unif : Set (Pt ≃ₜ Disc)
  /-- The differential at `x` of a biholomorphic map `(D_x, x) → (𝔻, 0)`. -/
  diff : (Pt ≃ₜ Disc) → (Tan ≃ₗ[ℂ] ℂ)
  nonempty_unif : unif.Nonempty
  map_pt : ∀ h ∈ unif, h pt = Disc.zero
  /-- The composition with a rotation is again biholomorphic. -/
  rot_mem : ∀ h ∈ unif, ∀ θ, h.trans (rotD θ) ∈ unif
  /-- Two biholomorphic maps `(D_x, x) → (𝔻, 0)` differ by a rotation. -/
  exists_rot : ∀ h ∈ unif, ∀ h' ∈ unif, ∃ θ, h' = h.trans (rotD θ)
  /-- The differential of `e^{2πiθ}h` is `e^{2πiθ}` times the differential of `h`. -/
  diff_rot : ∀ h ∈ unif, ∀ θ v, diff (h.trans (rotD θ)) v = cis θ * diff h v

namespace PointedDisk

attribute [instance] PointedDisk.top PointedDisk.addCommGroup PointedDisk.module

variable (D : PointedDisk)

/-- The disk is compact. -/
instance : CompactSpace D.Pt := D.nonempty_unif.some.symm.compactSpace

instance : T2Space D.Pt := D.nonempty_unif.some.isEmbedding.t2Space

/-- The multiplication by `e^{2πiθ}` on `T_xD_x`, as a real linear map. -/
def mulTan (θ : S1) : D.Tan ≃ₗ[ℝ] D.Tan :=
  (LinearEquiv.smulOfNeZero ℂ D.Tan (cis θ) (cis_ne_zero θ)).restrictScalars ℝ

@[simp] lemma mulTan_apply (θ : S1) (v : D.Tan) : D.mulTan θ v = cis θ • v := rfl

/-- **The set `𝕊_x` of decorations of `x`**: the oriented real lines of `T_xD_x`. -/
def Dec : Type := Module.Ray ℝ D.Tan

variable {D}

/-- The action of a real linear isomorphism `T_xD_x → ℂ` on decorations. -/
def Dec.map (L : D.Tan ≃ₗ[ℝ] ℂ) (x : D.Dec) : Module.Ray ℝ ℂ := Module.Ray.map L x

/-- The positive real line in `T_0𝔻 = ℂ`. -/
def posRay : Module.Ray ℝ ℂ := rayOfNeZero ℝ 1 one_ne_zero

/-- The biholomorphic map `h` maps the decoration `x̂` to the positive real line. -/
def Normalizes (h : D.Pt ≃ₜ Disc) (x : D.Dec) : Prop :=
  Dec.map ((D.diff h).restrictScalars ℝ) x = posRay

/-- The oriented line spanned by `v ≠ 0`. -/
def Dec.mk (v : D.Tan) (hv : v ≠ 0) : D.Dec := rayOfNeZero ℝ v hv

@[elab_as_elim]
lemma Dec.ind {C : D.Dec → Prop} (h : ∀ v hv, C (Dec.mk v hv)) (x : D.Dec) : C x :=
  Module.Ray.ind ℝ h x

lemma Dec.mk_eq_mk {v w : D.Tan} {hv : v ≠ 0} {hw : w ≠ 0} :
    Dec.mk v hv = Dec.mk w hw ↔ SameRay ℝ v w := ray_eq_iff hv hw

/-- Two complex numbers span the same oriented line if and only if `z/|z| = w/|w|`. -/
lemma sameRay_one_iff {z : ℂ} : SameRay ℝ z 1 ↔ z = (‖z‖ : ℂ) := by
  rw [sameRay_iff_norm_smul_eq]
  simp only [norm_one, one_smul, Complex.real_smul, mul_one]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma normalizes_mk {h : D.Pt ≃ₜ Disc} {v : D.Tan} {hv : v ≠ 0} :
    Normalizes h (Dec.mk v hv) ↔ D.diff h v = (‖D.diff h v‖ : ℂ) := by
  have h1 : D.diff h v ≠ 0 := (D.diff h).map_ne_zero_iff.2 hv
  rw [← sameRay_one_iff]
  exact ray_eq_iff h1 one_ne_zero

/-- The decoration `θ ∗ x̂ = e^{2πiθ}x̂`. -/
def Dec.turn (θ : S1) (x : D.Dec) : D.Dec := Module.Ray.map (D.mulTan θ) x

lemma Dec.turn_mk (θ : S1) (v : D.Tan) (hv : v ≠ 0) :
    Dec.turn θ (Dec.mk v hv) = Dec.mk (cis θ • v) (smul_ne_zero (cis_ne_zero θ) hv) := rfl

/-- **The action of `S¹` on decorations**, `θ ∗ x̂ = e^{2πiθ}x̂` (B.1), written `θ +ᵥ x̂`. -/
instance : AddAction S1 D.Dec where
  vadd := Dec.turn
  zero_vadd x := by
    induction x using Dec.ind with | h v hv =>
    exact (Dec.turn_mk 0 v hv).trans (Dec.mk_eq_mk.2 (by rw [cis_zero, one_smul]))
  add_vadd θ θ' x := by
    induction x using Dec.ind with | h v hv =>
    change Dec.turn _ _ = Dec.turn _ (Dec.turn _ _)
    rw [Dec.turn_mk, Dec.turn_mk, Dec.turn_mk]
    exact Dec.mk_eq_mk.2 (by rw [cis_add, mul_smul])

lemma vadd_mk (θ : S1) (v : D.Tan) (hv : v ≠ 0) :
    θ +ᵥ (Dec.mk v hv) = Dec.mk (cis θ • v) (smul_ne_zero (cis_ne_zero θ) hv) := rfl

/-- **Existence and uniqueness of `h_x̂`** (Appendix B.1): for every decoration `x̂` there is a unique
biholomorphic map `(D_x, x) → (𝔻, 0)` which maps `x̂` to the positive real line. -/
theorem existsUnique_unif (x : D.Dec) : ∃! h : D.Pt ≃ₜ Disc, h ∈ D.unif ∧ Normalizes h x := by
  induction x using Dec.ind with | h v hv =>
  obtain ⟨h₀, h₀m⟩ := D.nonempty_unif
  set w := D.diff h₀ v with hw
  have hw0 : w ≠ 0 := (D.diff h₀).map_ne_zero_iff.2 hv
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
  obtain ⟨θ, hθ⟩ := exists_cis (w := (‖w‖ : ℂ) / w) (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)])
  have key : ∀ τ, Normalizes (h₀.trans (rotD τ)) (Dec.mk v hv) ↔ τ = θ := by
    intro τ
    rw [normalizes_mk, D.diff_rot _ h₀m, ← hw, norm_mul, norm_cis, one_mul]
    rw [← eq_div_iff hw0, ← hθ]
    exact cis_injective.eq_iff
  refine ⟨h₀.trans (rotD θ), ⟨D.rot_mem _ h₀m _, (key θ).2 rfl⟩, ?_⟩
  rintro h' ⟨hm, hN⟩
  obtain ⟨τ, rfl⟩ := D.exists_rot _ h₀m _ hm
  rw [(key τ).1 hN]

/-- **The biholomorphic map `h_x̂ : (D_x, x) → (𝔻, 0)`** which maps the decoration `x̂` to the
positive real line. -/
def h (D : PointedDisk) (x : D.Dec) : D.Pt ≃ₜ Disc := (existsUnique_unif x).choose

lemma h_mem (x : D.Dec) : D.h x ∈ D.unif := (existsUnique_unif x).choose_spec.1.1

lemma h_normalizes (x : D.Dec) : Normalizes (D.h x) x := (existsUnique_unif x).choose_spec.1.2

lemma h_unique {x : D.Dec} {g : D.Pt ≃ₜ Disc} (hg : g ∈ D.unif) (hN : Normalizes g x) :
    g = D.h x := (existsUnique_unif x).unique ⟨hg, hN⟩ (existsUnique_unif x).choose_spec.1

@[simp] lemma h_pt (x : D.Dec) : D.h x D.pt = Disc.zero := D.map_pt _ (h_mem x)

@[simp] lemma h_symm_zero (x : D.Dec) : (D.h x).symm Disc.zero = D.pt := by
  rw [← h_pt x, Homeomorph.symm_apply_apply]

/-- **`h_{θ∗x̂} = e^{-2πiθ}h_x̂`** (see the header for (B.9)). -/
theorem h_vadd (θ : S1) (x : D.Dec) : D.h (θ +ᵥ x) = (D.h x).trans (rotD (-θ)) := by
  refine (h_unique (D.rot_mem _ (h_mem x) _) ?_).symm
  have key : ∀ g ∈ D.unif, Normalizes g x → Normalizes (g.trans (rotD (-θ))) (θ +ᵥ x) := by
    induction x using Dec.ind with | h v hv =>
    intro g hg hN
    rw [normalizes_mk] at hN
    rw [vadd_mk, normalizes_mk, D.diff_rot _ hg, map_smul, smul_eq_mul, ← mul_assoc, cis_neg_mul,
      one_mul]
    exact hN
  exact key _ (h_mem x) (h_normalizes x)

/-- `h_{θ∗x̂}(z) = e^{-2πiθ}h_x̂(z)`. -/
theorem coe_h_vadd (θ : S1) (x : D.Dec) (z : D.Pt) :
    (D.h (θ +ᵥ x) z : ℂ) = cis (-θ) * D.h x z := by
  rw [h_vadd]; rfl

/-- A decoration is determined by its map `h_x̂`. -/
theorem h_injective : Injective D.h := by
  intro x x' hxx
  have h1 := h_normalizes x
  have h2 := h_normalizes x'
  rw [hxx] at h1
  exact (Module.Ray.map ((D.diff (D.h x')).restrictScalars ℝ)).injective (h1.trans h2.symm)

/-- Every biholomorphic map `(D_x, x) → (𝔻, 0)` is `h_x̂` for a unique decoration `x̂`. -/
theorem exists_h_eq {g : D.Pt ≃ₜ Disc} (hg : g ∈ D.unif) (x : D.Dec) :
    ∃ θ : S1, D.h (θ +ᵥ x) = g := by
  obtain ⟨τ, rfl⟩ := D.exists_rot _ (h_mem x) _ hg
  exact ⟨-τ, by rw [h_vadd, neg_neg]⟩

lemma vadd_eq_self {θ : S1} {x : D.Dec} (h : θ +ᵥ x = x) : θ = 0 := by
  have h1 := coe_h_vadd θ x ((D.h x).symm ⟨1, by simp⟩)
  rw [h, Homeomorph.apply_symm_apply, mul_one] at h1
  have h2 : cis (-θ) = cis 0 := by rw [cis_zero]; exact h1.symm
  exact neg_eq_zero.1 (cis_injective h2)

lemma exists_vadd (x x' : D.Dec) : ∃ θ : S1, θ +ᵥ x = x' := by
  obtain ⟨θ, hθ⟩ := exists_h_eq (h_mem x') x
  exact ⟨θ, h_injective hθ⟩

instance : Nonempty D.Dec := by
  obtain ⟨h₀, h₀m⟩ := D.nonempty_unif
  exact ⟨Dec.mk ((D.diff h₀).symm 1) ((D.diff h₀).symm.map_ne_zero_iff.2 one_ne_zero)⟩

/-- **The action of `S¹` on the decorations of `x` is free and transitive.**  `x̂' -ᵥ x̂` is the angle
from `x̂` to `x̂'`. -/
instance : AddTorsor S1 D.Dec where
  vsub x' x := (exists_vadd x x').choose
  vsub_vadd' x' x := (exists_vadd x x').choose_spec
  vadd_vsub' θ x := by
    have h1 : (exists_vadd x (θ +ᵥ x)).choose +ᵥ x = θ +ᵥ x := (exists_vadd x (θ +ᵥ x)).choose_spec
    have h2 : (-θ + (exists_vadd x (θ +ᵥ x)).choose) +ᵥ x = x := by
      rw [add_vadd, h1, ← add_vadd, neg_add_cancel, zero_vadd]
    exact (neg_add_eq_zero.1 (vadd_eq_self h2)).symm

/-! ## 4. Holomorphic polar coordinates -/

variable (D) in
/-- The punctured disk `D_x ∖ {x}`. -/
abbrev Punct := {z : D.Pt // z ≠ D.pt}

lemma h_ne_zero_iff (x : D.Dec) (z : D.Pt) : z ≠ D.pt ↔ (D.h x z : ℂ) ≠ 0 := by
  refine not_congr ⟨fun h => by rw [h, h_pt]; rfl, fun h => ?_⟩
  exact (D.h x).injective ((Subtype.ext h : D.h x z = Disc.zero).trans (h_pt x).symm)

/-- `h_x̂` on the punctured disks. -/
def hPunct (x : D.Dec) : D.Punct ≃ₜ PDisc := (D.h x).subtype (h_ne_zero_iff x)

/-- **Positive holomorphic polar coordinates** `σ⁺_x̂(s,t) = h_x̂⁻¹(e^{-2π(s+it)})`, a homeomorphism
from `ℝ⁺ × S¹` onto `D_x ∖ {x}`. -/
def sigmaP (x : D.Dec) : HalfP ≃ₜ D.Punct := polarD.trans (hPunct x).symm

/-- **Negative holomorphic polar coordinates** `σ⁻_x̂(s',t') = h_x̂⁻¹(e^{2π(s'+it')})`, a homeomorphism
from `ℝ⁻ × S¹` onto `D_x ∖ {x}`. -/
def sigmaN (x : D.Dec) : HalfN ≃ₜ D.Punct := flipNP.trans (sigmaP x)

lemma sigmaN_apply (x : D.Dec) (p : HalfN) : sigmaN x p = sigmaP x (flipNP p) := rfl

lemma h_sigmaP (x : D.Dec) (p : HalfP) : D.h x (sigmaP x p).1 = (polarD p).1 :=
  (D.h x).apply_symm_apply _

/-- `h_x̂(σ⁺_x̂(s,t)) = e^{-2πs}e^{-2πit}`. -/
lemma coe_h_sigmaP (x : D.Dec) (p : HalfP) :
    (D.h x (sigmaP x p).1 : ℂ) = (Real.exp (-(2 * Real.pi * p.1.1)) : ℂ) * cis (-p.2) := by
  rw [h_sigmaP, coe_polarD]

/-- `h_x̂(σ⁻_x̂(s',t')) = e^{2πs'}e^{2πit'}`. -/
lemma coe_h_sigmaN (x : D.Dec) (p : HalfN) :
    (D.h x (sigmaN x p).1 : ℂ) = (Real.exp (2 * Real.pi * p.1.1) : ℂ) * cis p.2 := by
  rw [sigmaN_apply, coe_h_sigmaP]
  simp [flipNP]

lemma eq_of_h_eq {x : D.Dec} {z w : D.Punct} (h : (D.h x z.1 : ℂ) = D.h x w.1) : z = w :=
  Subtype.ext ((D.h x).injective (Subtype.ext h))

/-- `σ⁺_{τ∗x̂}(s,t) = σ⁺_x̂(s,t-τ)`. -/
theorem sigmaP_vadd (τ : S1) (x : D.Dec) (p : HalfP) :
    sigmaP (τ +ᵥ x) p = sigmaP x (turnP (-τ) p) := by
  refine eq_of_h_eq (x := τ +ᵥ x) ?_
  rw [coe_h_vadd _ _ (sigmaP x _).1, h_sigmaP, h_sigmaP, polarD_turnP, neg_neg, ← mul_assoc,
    cis_neg_mul, one_mul]

/-- `σ⁻_{τ∗x̂}(s',t') = σ⁻_x̂(s',t'+τ)`. -/
theorem sigmaN_vadd (τ : S1) (x : D.Dec) (p : HalfN) :
    sigmaN (τ +ᵥ x) p = sigmaN x (turnN τ p) := by
  rw [sigmaN_apply, sigmaP_vadd, sigmaN_apply]
  congr 1
  refine Prod.ext rfl ?_
  change -p.2 + -τ = -(p.2 + τ)
  rw [neg_add]

/-! ## 5. The automorphism group of a disk -/

variable (D) in
/-- The group of the biholomorphic maps `(D_x, x) → (D_x, x)`: the homeomorphisms `g` for which
`h ∘ g` is biholomorphic when `h : (D_x, x) → (𝔻, 0)` is. -/
def autGroup : Subgroup (D.Pt ≃ₜ D.Pt) where
  carrier := {g | ∀ h ∈ D.unif, g.trans h ∈ D.unif}
  one_mem' := fun h hh => hh
  mul_mem' := fun {a b} ha hb h hh => hb _ (ha h hh)
  inv_mem' := fun {g} hg h hh => by
    obtain ⟨θ, hθ⟩ := D.exists_rot h hh _ (hg h hh)
    have : (g⁻¹ : D.Pt ≃ₜ D.Pt).trans h = h.trans (rotD (-θ)) := by
      ext z
      have h1 := congrArg (fun f : D.Pt ≃ₜ Disc => (f (g⁻¹ z) : ℂ)) hθ
      have h2 : g (g⁻¹ z) = z := g.apply_symm_apply z
      simp only [Homeomorph.trans_apply, h2, coe_rotD] at h1 ⊢
      rw [h1, ← mul_assoc, cis_neg_mul, one_mul]
    rw [this]; exact D.rot_mem _ hh _

variable (D) in
/-- The biholomorphic maps `(D_x, x) → (D_x, x)`. -/
abbrev Aut := D.autGroup

/-- The rotation `R_θ = h⁻¹ ∘ e^{2πiθ} ∘ h` of `D_x`; it does not depend on `h` (`h_rot`). -/
def rot (θ : S1) : D.Aut :=
  ⟨(D.h (Classical.arbitrary _)).trans ((rotD θ).trans (D.h (Classical.arbitrary _)).symm), by
    intro h hh
    obtain ⟨τ, rfl⟩ := D.exists_rot _ (h_mem (Classical.arbitrary _)) _ hh
    convert D.rot_mem _ hh θ using 1
    ext z
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, coe_rotD]
    ring⟩

/-- `h ∘ R_θ = e^{2πiθ}h` for every biholomorphic `h : (D_x, x) → (𝔻, 0)`. -/
lemma h_rot (θ : S1) {h : D.Pt ≃ₜ Disc} (hh : h ∈ D.unif) :
    (rot (D := D) θ).1.trans h = h.trans (rotD θ) := by
  obtain ⟨τ, rfl⟩ := D.exists_rot _ (h_mem (Classical.arbitrary _)) _ hh
  ext z
  simp only [rot, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, coe_rotD]
  ring

lemma coe_h_rot (θ : S1) (x : D.Dec) (z : D.Pt) :
    (D.h x ((rot θ : D.Aut).1 z) : ℂ) = cis θ * D.h x z :=
  congrArg (fun f : D.Pt ≃ₜ Disc => (f z : ℂ)) (h_rot θ (h_mem x))

lemma aut_ext {g g' : D.Aut} (x : D.Dec)
    (h : ∀ z, (D.h x (g.1 z) : ℂ) = D.h x (g'.1 z)) : g = g' :=
  Subtype.ext (Homeomorph.ext fun z => (D.h x).injective (Subtype.ext (h z)))

/-- **The automorphism group of `(D_x, x)` is the circle**: every biholomorphic map
`(D_x, x) → (D_x, x)` is a rotation `R_θ`, with a unique `θ ∈ S¹`. -/
def rotEquiv : Multiplicative S1 ≃* D.Aut where
  toFun θ := rot (Multiplicative.toAdd θ)
  invFun g := Multiplicative.ofAdd
    (D.exists_rot _ (h_mem (Classical.arbitrary _)) _
      (g.2 _ (h_mem (Classical.arbitrary _)))).choose
  left_inv θ := by
    set x : D.Dec := Classical.arbitrary _
    have hs := (D.exists_rot _ (h_mem x) _ ((rot (Multiplicative.toAdd θ) : D.Aut).2 _
      (h_mem x))).choose_spec
    replace hs := (h_rot _ (h_mem x)).symm.trans hs
    have h1 := congrArg (fun f : D.Pt ≃ₜ Disc => (f ((D.h x).symm ⟨1, by simp⟩) : ℂ)) hs
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, coe_rotD, mul_one] at h1
    exact (cis_injective h1).symm
  right_inv g := by
    set x : D.Dec := Classical.arbitrary _
    have hs := (D.exists_rot _ (h_mem x) _ (g.2 _ (h_mem x))).choose_spec
    refine aut_ext x fun z => ?_
    rw [coe_h_rot]
    exact (congrArg (fun f : D.Pt ≃ₜ Disc => (f z : ℂ)) hs).symm
  map_mul' θ θ' := by
    refine aut_ext (Classical.arbitrary _) fun z => ?_
    change _ = (D.h _ ((rot (Multiplicative.toAdd θ) : D.Aut).1
      ((rot (Multiplicative.toAdd θ') : D.Aut).1 z)) : ℂ)
    rw [coe_h_rot, coe_h_rot, coe_h_rot, toAdd_mul, cis_add, mul_assoc]

@[simp] lemma rotEquiv_apply (θ : Multiplicative S1) :
    rotEquiv (D := D) θ = rot (Multiplicative.toAdd θ) := rfl

lemma exists_rot_eq (g : D.Aut) : ∃ θ : S1, rot θ = g :=
  ⟨Multiplicative.toAdd (rotEquiv.symm g), rotEquiv.apply_symm_apply g⟩

/-- The differential `T_xg : T_xD_x → T_xD_x` of an automorphism `g`; it is characterized by
`d(h ∘ g) = dh ∘ Tg` (`diff_tan`). -/
def tan (g : D.Aut) : D.Tan ≃ₗ[ℂ] D.Tan :=
  (D.diff (g.1.trans (D.h (Classical.arbitrary _)))).trans
    (D.diff (D.h (Classical.arbitrary _))).symm

/-- The differential of the rotation `R_θ` is the multiplication by `e^{2πiθ}`. -/
lemma tan_rot (θ : S1) (v : D.Tan) : tan (rot θ : D.Aut) v = cis θ • v := by
  rw [tan, LinearEquiv.trans_apply, h_rot _ (h_mem _), D.diff_rot _ (h_mem _),
    LinearEquiv.symm_apply_eq, map_smul, smul_eq_mul]

/-- **The chain rule** `dh ∘ T_xg = d(h ∘ g)`. -/
lemma diff_tan (g : D.Aut) {h : D.Pt ≃ₜ Disc} (hh : h ∈ D.unif) (v : D.Tan) :
    D.diff h (tan g v) = D.diff (g.1.trans h) v := by
  obtain ⟨θ, rfl⟩ := exists_rot_eq g
  rw [tan_rot, h_rot _ hh, D.diff_rot _ hh, map_smul, smul_eq_mul]

/-- The decoration `Tg·x̂`. -/
def Dec.push (g : D.Aut) (x : D.Dec) : D.Dec := Module.Ray.map ((tan g).restrictScalars ℝ) x

lemma push_rot (θ : S1) (x : D.Dec) : Dec.push (rot θ) x = θ +ᵥ x := by
  induction x using Dec.ind with | h v hv =>
  exact Dec.mk_eq_mk.2 (by
    change SameRay ℝ (tan (rot θ) v) (cis θ • v)
    rw [tan_rot])

/-- The action `x̂ ↦ Tg·x̂` of the automorphism group on decorations. -/
instance : MulAction D.Aut D.Dec where
  smul := Dec.push
  one_smul x := by
    have : (1 : D.Aut) = rot 0 := (rotEquiv (D := D)).map_one.symm
    change Dec.push 1 x = x
    rw [this, push_rot, zero_vadd]
  mul_smul g g' x := by
    obtain ⟨θ, rfl⟩ := exists_rot_eq g
    obtain ⟨θ', rfl⟩ := exists_rot_eq g'
    change Dec.push _ x = Dec.push _ (Dec.push _ x)
    have : (rot θ * rot θ' : D.Aut) = rot (θ + θ') :=
      ((rotEquiv (D := D)).map_mul (Multiplicative.ofAdd θ) (Multiplicative.ofAdd θ')).symm
    rw [this, push_rot, push_rot, push_rot, add_vadd]

/-- **The rotation `R_θ` acts on decorations by `θ`**: `TR_θ·x̂ = θ ∗ x̂`. -/
theorem rot_smul (θ : S1) (x : D.Dec) : (rot θ : D.Aut) • x = θ +ᵥ x := push_rot θ x

/-- `h_{Tg·x̂} ∘ g = h_x̂`. -/
theorem h_smul (g : D.Aut) (x : D.Dec) (z : D.Pt) : D.h (g • x) (g.1 z) = D.h x z := by
  obtain ⟨θ, rfl⟩ := exists_rot_eq g
  refine Subtype.ext ?_
  rw [rot_smul, coe_h_vadd, coe_h_rot, ← mul_assoc, cis_neg_mul, one_mul]

/-- `g x = x`. -/
@[simp] lemma aut_pt (g : D.Aut) : g.1 D.pt = D.pt := by
  have x : D.Dec := Classical.arbitrary _
  exact (D.h (g • x)).injective (by rw [h_smul, h_pt, h_pt])

/-- `g` on the punctured disk. -/
def autPunct (g : D.Aut) : D.Punct ≃ₜ D.Punct := g.1.subtype fun z =>
  not_congr ⟨fun h => by rw [h, aut_pt], fun h => g.1.injective (h.trans (aut_pt g).symm)⟩

@[simp] lemma coe_autPunct (g : D.Aut) (z : D.Punct) : (autPunct g z).1 = g.1 z.1 := rfl

/-- `σ⁺_{Tg·x̂} = g ∘ σ⁺_x̂`. -/
theorem sigmaP_smul (g : D.Aut) (x : D.Dec) (p : HalfP) :
    sigmaP (g • x) p = autPunct g (sigmaP x p) := by
  refine eq_of_h_eq (x := g • x) ?_
  rw [coe_autPunct, h_smul, h_sigmaP, h_sigmaP]

/-- `σ⁻_{Tg·x̂} = g ∘ σ⁻_x̂`. -/
theorem sigmaN_smul (g : D.Aut) (x : D.Dec) (p : HalfN) :
    sigmaN (g • x) p = autPunct g (sigmaN x p) := sigmaP_smul g x _

end PointedDisk

end SFT
