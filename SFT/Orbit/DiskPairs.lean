import SFT.Orbit.PointedDisk

/-!
# Ordered disk pairs, natural angles, and the glued cylinder `Z_a`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B.1.

* `DiskPair`: an ordered nodal disk pair `(D_x ⊔ D_y, (x, y))`; `D.X` is the disk of the lower nodal
  point `x`, `D.Y` the disk of the upper nodal point `y`.
* **Natural angles** (B.2): `Angle D` is the set of the classes `[x̂, ŷ]` of pairs of decorations
  under `(x̂, ŷ) ~ (θ ∗ x̂, (-θ) ∗ ŷ)`.  For fixed `(x̂₀, ŷ₀)` the map (B.3),
  `[θ ∗ x̂₀, θ' ∗ ŷ₀] ↦ θ + θ'`, is a bijection `Angle D ≃ S¹` (`angleEquiv`), and two such maps differ
  by a rotation (`angleEquiv_change`).
* The sets of decorations and of natural angles are smooth circles: `decDiffeo`, `angleDiffeo` for
  every choice of base decorations.
* **Natural gluing parameters** `r·[x̂, ŷ]`, `0 ≤ r < 1/4`: `GluePar D`, with the bijection
  `chart x̂₀ ŷ₀` onto the disk of radius `1/4` in `ℂ`, `r·[θ ∗ x̂₀, θ' ∗ ŷ₀] ↦ r e^{2πi(θ+θ')}`; two such
  bijections differ by a rotation (`GluePar.chart_change`).
* **The glued cylinder** (B.6): `glued r [x̂, ŷ] = {(z, z') | h_x̂(z)h_ŷ(z') = e^{-2πφ(r)}}`, which does not
  depend on the representative; `gluedCyl` is the homeomorphism (B.11)
  `[0,R] × S¹ → Z_a`, `(s,t) ↦ (σ⁺_x̂(s,t), σ⁻_ŷ(s-R,t))`, `R = φ(r)`; `Z_a = Z_b` only for `a = b`
  (`glued_injective`).
* **Transport to coordinates.**  Fix `(x̂₀, ŷ₀)`.  A gluing parameter with
  `chart x̂₀ ŷ₀ a = |a|e^{-2πiϑ}` has the angle `[x̂₀, (-ϑ) ∗ ŷ₀]`, and in the coordinates `σ⁺_x̂₀`, `σ⁻_ŷ₀`
  the surface `Z_a` is given by `s' = s - R`, `t' = t - ϑ` (`mem_glued_coord`, `mem_Z_iff_sh`).  This is
  the convention of `GWMemoir.Neck` (`glLength`, `glTwist`, `sh`).
* **The automorphism group** `D.Aut` of the ordered disk pair, `S¹ × S¹` by `autEquiv`, acts on
  angles by `g·[x̂, ŷ] = [Tg·x̂, Tg·ŷ]`, and `g(Z_a) = Z_{g·a}` (`image_glued`).
-/

set_option autoImplicit false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk

/-- **An ordered disk pair** `D = (D_x ⊔ D_y, (x, y))`. -/
structure DiskPair where
  /-- The disk `D_x` of the lower nodal point. -/
  X : PointedDisk
  /-- The disk `D_y` of the upper nodal point. -/
  Y : PointedDisk

/-! ## 1. The smooth structure of the set of decorations -/

namespace PointedDisk

variable {D : PointedDisk}

/-- `x̂ ↦ x̂ -ᵥ x̂₀`, the inverse of `θ ↦ θ ∗ x̂₀`. -/
def decEquiv (x₀ : D.Dec) : D.Dec ≃ S1 := (Equiv.vaddConst x₀).symm

@[simp] lemma decEquiv_apply (x₀ x : D.Dec) : decEquiv x₀ x = x -ᵥ x₀ := rfl

@[simp] lemma decEquiv_symm_apply (x₀ : D.Dec) (θ : S1) : (decEquiv x₀).symm θ = θ +ᵥ x₀ := rfl

instance : TopologicalSpace D.Dec :=
  TopologicalSpace.induced (decEquiv (Classical.arbitrary _)) inferInstance

/-- The homeomorphism which defines the topology of `D.Dec`. -/
def decHomeo₀ : D.Dec ≃ₜ S1 :=
  (decEquiv (Classical.arbitrary D.Dec)).toHomeomorphOfIsInducing ⟨rfl⟩

instance : ChartedSpace ℝ D.Dec := Transport.chartedSpace decHomeo₀

instance : IsManifold 𝓘(ℝ, ℝ) ∞ D.Dec := Transport.isManifold decHomeo₀

/-- The rotation by `c` as a diffeomorphism of `S¹`. -/
def addDiffeo (c : S1) : S1 ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ S1 where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.add contMDiff_const

/-- **The set of decorations is a smooth circle**: for every decoration `x̂₀` the map
`x̂ ↦ x̂ -ᵥ x̂₀`, the inverse of `θ ↦ θ ∗ x̂₀`, is a diffeomorphism onto `S¹`. -/
def decDiffeo (x₀ : D.Dec) : D.Dec ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ S1 :=
  (Transport.diffeo (I := 𝓘(ℝ, ℝ)) (n := ∞) (decHomeo₀ (D := D))).trans
    (addDiffeo ((Classical.arbitrary D.Dec) -ᵥ x₀))

@[simp] lemma decDiffeo_apply (x₀ : D.Dec) (x : D.Dec) :
    decDiffeo x₀ x = x -ᵥ x₀ := vsub_add_vsub_cancel x (Classical.arbitrary D.Dec) x₀

@[simp] lemma decDiffeo_symm_apply (x₀ : D.Dec) (θ : S1) :
    (decDiffeo x₀).symm θ = θ +ᵥ x₀ := by
  refine (decDiffeo x₀).injective (((decDiffeo x₀).apply_symm_apply θ).trans ?_)
  exact ((decDiffeo_apply x₀ _).trans (vadd_vsub θ x₀)).symm

/-- The actions of the automorphism group and of `S¹` on decorations commute. -/
lemma smul_vadd_comm (g : D.Aut) (θ : S1) (x : D.Dec) : g • (θ +ᵥ x) = θ +ᵥ (g • x) := by
  obtain ⟨τ, rfl⟩ := exists_rot_eq g
  rw [rot_smul, rot_smul, ← add_vadd, ← add_vadd, add_comm]

end PointedDisk

namespace DiskPair

variable (D : DiskPair)

/-! ## 2. Natural angles -/

/-- `(x̂, ŷ) ~ (θ ∗ x̂, (-θ) ∗ ŷ)`. -/
def angleSetoid : Setoid (D.X.Dec × D.Y.Dec) where
  r p q := ∃ θ : S1, q = (θ +ᵥ p.1, (-θ) +ᵥ p.2)
  iseqv :=
    { refl := fun p => ⟨0, by simp⟩
      symm := by
        rintro p _ ⟨θ, rfl⟩
        refine ⟨-θ, ?_⟩
        simp only [← add_vadd, neg_neg, neg_add_cancel, add_neg_cancel, zero_vadd]
      trans := by
        rintro p _ _ ⟨θ, rfl⟩ ⟨θ', rfl⟩
        exact ⟨θ' + θ, by simp only [← add_vadd, neg_add]⟩ }

/-- **The set `𝕊_{x,y}` of natural angles** `[x̂, ŷ]` (B.2). -/
def Angle : Type := Quotient D.angleSetoid

variable {D}

/-- The natural angle `[x̂, ŷ]`. -/
def ang (x : D.X.Dec) (y : D.Y.Dec) : D.Angle := Quotient.mk D.angleSetoid (x, y)

lemma ang_eq_iff {x x' : D.X.Dec} {y y' : D.Y.Dec} :
    ang x y = ang x' y' ↔ ∃ θ : S1, x' = θ +ᵥ x ∧ y' = (-θ) +ᵥ y := by
  refine (Quotient.eq (r := D.angleSetoid)).trans ?_
  exact exists_congr fun θ => Prod.ext_iff

/-- `[θ ∗ x̂, (-θ) ∗ ŷ] = [x̂, ŷ]`. -/
lemma ang_vadd (θ : S1) (x : D.X.Dec) (y : D.Y.Dec) : ang (θ +ᵥ x) ((-θ) +ᵥ y) = ang x y :=
  (ang_eq_iff.2 ⟨θ, rfl, rfl⟩).symm

/-- `[θ ∗ x̂, ŷ] = [x̂, θ ∗ ŷ]`. -/
lemma ang_vadd_left (θ : S1) (x : D.X.Dec) (y : D.Y.Dec) : ang (θ +ᵥ x) y = ang x (θ +ᵥ y) := by
  rw [← ang_vadd θ x (θ +ᵥ y), ← add_vadd, neg_add_cancel, zero_vadd]

@[elab_as_elim]
lemma Angle.ind {C : D.Angle → Prop} (h : ∀ x y, C (ang x y)) (α : D.Angle) : C α :=
  Quotient.ind (s := D.angleSetoid) (fun p => h p.1 p.2) α

/-- Every angle has a unique representative with a prescribed first entry. -/
lemma existsUnique_ang (x : D.X.Dec) (α : D.Angle) : ∃! y, ang x y = α := by
  induction α using Angle.ind with | h x' y' =>
  refine ⟨(x' -ᵥ x) +ᵥ y', ?_, ?_⟩
  · change ang x _ = _
    rw [← ang_vadd_left, vsub_vadd]
  · intro y hy
    obtain ⟨θ, h1, h2⟩ := ang_eq_iff.1 hy
    rw [h1, h2, vadd_vsub, ← add_vadd, add_neg_cancel, zero_vadd]

/-- **The coordinate (B.3) on natural angles**, `[θ ∗ x̂₀, θ' ∗ ŷ₀] ↦ θ + θ'`. -/
def angleEquiv (x₀ : D.X.Dec) (y₀ : D.Y.Dec) : D.Angle ≃ S1 where
  toFun := Quotient.lift (s := D.angleSetoid) (fun p => (p.1 -ᵥ x₀) + (p.2 -ᵥ y₀)) (by
    rintro p _ ⟨θ, rfl⟩
    simp only [vadd_vsub_assoc]
    abel)
  invFun θ := ang x₀ (θ +ᵥ y₀)
  left_inv α := by
    induction α using Angle.ind with | h x y =>
    change ang x₀ (((x -ᵥ x₀) + (y -ᵥ y₀)) +ᵥ y₀) = _
    rw [add_vadd, vsub_vadd, ← ang_vadd_left, vsub_vadd]
  right_inv θ := by
    change (x₀ -ᵥ x₀) + ((θ +ᵥ y₀) -ᵥ y₀) = θ
    rw [vsub_self, vadd_vsub, zero_add]

@[simp] lemma angleEquiv_ang (x₀ x : D.X.Dec) (y₀ y : D.Y.Dec) :
    angleEquiv x₀ y₀ (ang x y) = (x -ᵥ x₀) + (y -ᵥ y₀) := rfl

@[simp] lemma angleEquiv_symm_apply (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (θ : S1) :
    (angleEquiv x₀ y₀).symm θ = ang x₀ (θ +ᵥ y₀) := rfl

/-- Two coordinates (B.3) differ by a rotation. -/
lemma angleEquiv_change (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (α : D.Angle) :
    angleEquiv x₁ y₁ α = angleEquiv x₀ y₀ α + ((x₀ -ᵥ x₁) + (y₀ -ᵥ y₁)) := by
  induction α using Angle.ind with | h x y =>
  simp only [angleEquiv_ang]
  rw [← vsub_add_vsub_cancel x x₀ x₁, ← vsub_add_vsub_cancel y y₀ y₁]
  abel

instance : Nonempty D.Angle := ⟨ang (Classical.arbitrary _) (Classical.arbitrary _)⟩

instance : TopologicalSpace D.Angle :=
  TopologicalSpace.induced (angleEquiv (Classical.arbitrary _) (Classical.arbitrary _))
    inferInstance

/-- The homeomorphism which defines the topology of `D.Angle`. -/
def angleHomeo₀ : D.Angle ≃ₜ S1 :=
  (angleEquiv (Classical.arbitrary D.X.Dec)
    (Classical.arbitrary D.Y.Dec)).toHomeomorphOfIsInducing ⟨rfl⟩

instance : ChartedSpace ℝ D.Angle := Transport.chartedSpace angleHomeo₀

instance : IsManifold 𝓘(ℝ, ℝ) ∞ D.Angle := Transport.isManifold angleHomeo₀

/-- **The set of natural angles is a smooth circle**: the coordinates (B.3) are diffeomorphisms,
for all base decorations. -/
def angleDiffeo (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    D.Angle ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ S1 :=
  (Transport.diffeo (I := 𝓘(ℝ, ℝ)) (n := ∞) (angleHomeo₀ (D := D))).trans
    (addDiffeo (((Classical.arbitrary D.X.Dec) -ᵥ x₀) + ((Classical.arbitrary D.Y.Dec) -ᵥ y₀)))

@[simp] lemma angleDiffeo_apply (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (α : D.Angle) :
    angleDiffeo x₀ y₀ α = angleEquiv x₀ y₀ α := (angleEquiv_change _ _ _ _ α).symm

/-! ## 3. Natural gluing parameters -/

variable (D) in
/-- `r·[x̂, ŷ] = r'·[x̂', ŷ']` if `r = r' = 0`, or `r = r'` and the angles agree. -/
def gluePairSetoid : Setoid (Ico (0 : ℝ) (1 / 4) × D.Angle) where
  r p q := p.1 = q.1 ∧ ((p.1 : ℝ) = 0 ∨ p.2 = q.2)
  iseqv :=
    { refl := fun p => ⟨rfl, Or.inr rfl⟩
      symm := fun {p q} h => ⟨h.1.symm, h.2.imp (fun h0 => by rw [← h.1]; exact h0) Eq.symm⟩
      trans := fun {p q s} h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h0 | h0
        · exact Or.inl h0
        · exact h'.2.imp (fun h1 => by rw [h.1]; exact h1) h0.trans⟩ }

variable (D) in
/-- **The set `𝔹_{x,y}` of natural gluing parameters** `r·[x̂, ŷ]`, `0 ≤ r < 1/4`. -/
def GluePar : Type := Quotient D.gluePairSetoid

namespace GluePar

/-- The gluing parameter `r·α`. -/
def mk (r : Ico (0 : ℝ) (1 / 4)) (α : D.Angle) : D.GluePar := Quotient.mk D.gluePairSetoid (r, α)

lemma mk_eq_mk {r r' : Ico (0 : ℝ) (1 / 4)} {α α' : D.Angle} :
    mk r α = mk r' α' ↔ r = r' ∧ ((r : ℝ) = 0 ∨ α = α') :=
  Quotient.eq (r := D.gluePairSetoid)

@[elab_as_elim]
lemma ind {C : D.GluePar → Prop} (h : ∀ r α, C (mk r α)) (a : D.GluePar) : C a :=
  Quotient.ind (s := D.gluePairSetoid) (fun p => h p.1 p.2) a

/-- The modulus `|a|` of `a = |a|·[x̂, ŷ]`. -/
def abs : D.GluePar → ℝ := Quotient.lift (s := D.gluePairSetoid) (fun p => (p.1 : ℝ))
  fun _ _ h => congrArg Subtype.val h.1

@[simp] lemma abs_mk (r : Ico (0 : ℝ) (1 / 4)) (α : D.Angle) : abs (mk r α) = r := rfl

/-- The value of the coordinate `r·[θ ∗ x̂₀, θ' ∗ ŷ₀] ↦ r e^{2πi(θ+θ')}`. -/
def coord (x₀ : D.X.Dec) (y₀ : D.Y.Dec) : D.GluePar → ℂ :=
  Quotient.lift (s := D.gluePairSetoid) (fun p => ((p.1 : ℝ) : ℂ) * cis (angleEquiv x₀ y₀ p.2)) (by
    rintro ⟨r, α⟩ ⟨r', α'⟩ ⟨h1, h2⟩
    change r = r' at h1
    subst h1
    rcases h2 with h2 | h2
    · change (r : ℝ) = 0 at h2
      simp [h2]
    · change α = α' at h2
      rw [h2])

@[simp] lemma coord_mk (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (r : Ico (0 : ℝ) (1 / 4)) (α : D.Angle) :
    coord x₀ y₀ (mk r α) = ((r : ℝ) : ℂ) * cis (angleEquiv x₀ y₀ α) := rfl

lemma norm_coord (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : D.GluePar) : ‖coord x₀ y₀ a‖ = abs a := by
  induction a using GluePar.ind with | h r α =>
  rw [coord_mk, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg r.2.1, abs_mk]

lemma exists_coord (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    ∃ a : D.GluePar, coord x₀ y₀ a = w := by
  by_cases h0 : w = 0
  · refine ⟨mk ⟨0, by norm_num⟩ (Classical.arbitrary _), ?_⟩
    rw [coord_mk, h0]; simp
  · obtain ⟨θ, hθ⟩ := exists_cis (w := w / ‖w‖) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)])
    refine ⟨mk ⟨‖w‖, norm_nonneg _, hw⟩ ((angleEquiv x₀ y₀).symm θ), ?_⟩
    rw [coord_mk, Equiv.apply_symm_apply, hθ, mul_div_cancel₀]
    exact_mod_cast norm_ne_zero_iff.2 h0

/-- **The coordinate on natural gluing parameters** (Appendix B.1): a bijection
`r·[θ ∗ x̂₀, θ' ∗ ŷ₀] ↦ r e^{2πi(θ+θ')}` onto the open disk of radius `1/4` in `ℂ`. -/
def chart (x₀ : D.X.Dec) (y₀ : D.Y.Dec) : D.GluePar ≃ Metric.ball (0 : ℂ) (1 / 4) :=
  Equiv.ofBijective
    (fun a => ⟨coord x₀ y₀ a, by
      rw [mem_ball_zero_iff, norm_coord]
      induction a using GluePar.ind with | h r α => exact r.2.2⟩) (by
    constructor
    · intro a b hab
      have hab : coord x₀ y₀ a = coord x₀ y₀ b := congrArg Subtype.val hab
      have hn : abs a = abs b := by rw [← norm_coord x₀ y₀, hab, norm_coord]
      induction a using GluePar.ind with | h r α =>
      induction b using GluePar.ind with | h r' α' =>
      obtain rfl : r = r' := Subtype.ext hn
      refine mk_eq_mk.2 ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_⟩
      rw [coord_mk, coord_mk] at hab
      exact (angleEquiv x₀ y₀).injective
        (cis_injective (mul_left_cancel₀ (by exact_mod_cast h0) hab))
    · rintro ⟨w, hw⟩
      obtain ⟨a, ha⟩ := exists_coord x₀ y₀ (mem_ball_zero_iff.1 hw)
      exact ⟨a, Subtype.ext ha⟩)

@[simp] lemma coe_chart (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : D.GluePar) :
    (chart x₀ y₀ a : ℂ) = coord x₀ y₀ a := rfl

/-- The coordinates for two choices of base decorations differ by a rotation of `ℂ`. -/
theorem chart_change (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) (a : D.GluePar) :
    (chart x₁ y₁ a : ℂ) = cis ((x₀ -ᵥ x₁) + (y₀ -ᵥ y₁)) * chart x₀ y₀ a := by
  induction a using GluePar.ind with | h r α =>
  rw [coe_chart, coe_chart, coord_mk, coord_mk, angleEquiv_change x₀ x₁ y₀ y₁, cis_add]
  ring

end GluePar

/-! ## 4. The glued cylinder `Z_a` -/

/-- **The glued surface** (B.6) for the gluing parameter `r·[x̂, ŷ]`, `r > 0`:
`{(z, z') | h_x̂(z)h_ŷ(z') = e^{-2πφ(r)}}`, `φ(r) = e^{1/r} - e`. -/
def glued (r : ℝ) : D.Angle → Set (D.X.Pt × D.Y.Pt) :=
  Quotient.lift (s := D.angleSetoid)
    (fun p => {z | (D.X.h p.1 z.1 : ℂ) * D.Y.h p.2 z.2 =
      (Real.exp (-(2 * Real.pi * expProfile r)) : ℂ)}) (by
    rintro p _ ⟨θ, rfl⟩
    ext z
    simp only [mem_ofPred_eq, coe_h_vadd, neg_neg]
    rw [show cis (-θ) * (D.X.h p.1 z.1 : ℂ) * (cis θ * D.Y.h p.2 z.2) =
      (cis (-θ) * cis θ) * ((D.X.h p.1 z.1 : ℂ) * D.Y.h p.2 z.2) by ring, cis_neg_mul, one_mul])

lemma mem_glued_ang {r : ℝ} {x : D.X.Dec} {y : D.Y.Dec} {z : D.X.Pt × D.Y.Pt} :
    z ∈ glued r (ang x y) ↔ (D.X.h x z.1 : ℂ) * D.Y.h y z.2 =
      (Real.exp (-(2 * Real.pi * expProfile r)) : ℂ) := Iff.rfl

/-- The points of `Z_a` in the polar coordinates of a representative `(x̂, ŷ)`: `s' = s - R` and
`t' = t`. -/
theorem mem_glued_sigma {r : ℝ} (x : D.X.Dec) (y : D.Y.Dec) (p : HalfP) (p' : HalfN) :
    ((sigmaP x p).1, (sigmaN y p').1) ∈ glued r (ang x y) ↔
      p'.1.1 = p.1.1 - expProfile r ∧ p'.2 = p.2 := by
  have hpi := Real.two_pi_pos
  rw [mem_glued_ang]
  change (D.X.h x (sigmaP x p).1 : ℂ) * D.Y.h y (sigmaN y p').1 = _ ↔ _
  have e : (D.X.h x (sigmaP x p).1 : ℂ) * D.Y.h y (sigmaN y p').1 =
      ((Real.exp (2 * Real.pi * (p'.1.1 - p.1.1)) : ℝ) : ℂ) * cis (p'.2 - p.2) := by
    rw [coe_h_sigmaP, coe_h_sigmaN, sub_eq_add_neg p'.2, cis_add,
      show 2 * Real.pi * (p'.1.1 - p.1.1) = -(2 * Real.pi * p.1.1) + 2 * Real.pi * p'.1.1 by ring,
      Real.exp_add]
    push_cast; ring
  rw [e]
  constructor
  · intro h
    have h1 := congrArg norm h
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)] at h1
    have h2 := Real.exp_injective h1
    have h3 : p'.1.1 - p.1.1 = -expProfile r := by
      have : 2 * Real.pi * (p'.1.1 - p.1.1) = 2 * Real.pi * (-expProfile r) := by rw [h2]; ring
      exact mul_left_cancel₀ hpi.ne' this
    rw [h2] at h
    have h4 : cis (p'.2 - p.2) = cis 0 := by
      rw [cis_zero]
      exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') (h.trans (mul_one _).symm)
    exact ⟨by linarith, sub_eq_zero.1 (cis_injective h4)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, sub_self, cis_zero, mul_one]
    congr 2; ring

/-- A point of `Z_a` does not involve the nodal points. -/
lemma ne_pt_of_mem_glued {r : ℝ} {α : D.Angle} {z : D.X.Pt × D.Y.Pt} (hz : z ∈ glued r α) :
    z.1 ≠ D.X.pt ∧ z.2 ≠ D.Y.pt := by
  induction α using Angle.ind with | h x y =>
  rw [mem_glued_ang] at hz
  have h0 : ((D.X.h x z.1 : ℂ) * D.Y.h y z.2) ≠ 0 := by
    rw [hz]; exact_mod_cast (Real.exp_pos _).ne'
  exact ⟨(h_ne_zero_iff x _).2 (left_ne_zero_of_mul h0),
    (h_ne_zero_iff y _).2 (right_ne_zero_of_mul h0)⟩

instance (r : ℝ) (α : D.Angle) : T2Space (glued r α) := inferInstance

/-- The point `(σ⁺_x̂(s,t), σ⁻_ŷ(s-R,t))` of `Z_a`, `(s,t) ∈ [0,R] × S¹`. -/
def cylPt (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) (q : Zcyl (expProfile r)) : D.X.Pt × D.Y.Pt :=
  ((sigmaP x (⟨q.1.1, mem_Ici.2 q.1.2.1⟩, q.2)).1,
    (sigmaN y (⟨q.1.1 - expProfile r, mem_Iic.2 (sub_nonpos.2 q.1.2.2)⟩, q.2)).1)

lemma cylPt_mem (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) (q : Zcyl (expProfile r)) :
    cylPt r x y q ∈ glued r (ang x y) := (mem_glued_sigma x y _ _).2 ⟨rfl, rfl⟩

lemma cylPt_injective (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) : Injective (cylPt r x y) := by
  intro q q' h
  have h2 := (sigmaP x).injective (Subtype.ext (congrArg Prod.fst h))
  exact Prod.ext (Subtype.ext (congrArg (fun p : HalfP => p.1.1) h2))
    (congrArg (fun p : HalfP => p.2) h2)

lemma exists_cylPt {r : ℝ} {x : D.X.Dec} {y : D.Y.Dec} {z : D.X.Pt × D.Y.Pt}
    (hz : z ∈ glued r (ang x y)) : ∃ q, cylPt r x y q = z := by
  obtain ⟨z, z'⟩ := z
  obtain ⟨h1, h2⟩ := ne_pt_of_mem_glued hz
  obtain ⟨p, hp⟩ := (sigmaP x).surjective ⟨z, h1⟩
  obtain ⟨p', hp'⟩ := (sigmaN y).surjective ⟨z', h2⟩
  have e1 : (sigmaP x p).1 = z := congrArg Subtype.val hp
  have e2 : (sigmaN y p').1 = z' := congrArg Subtype.val hp'
  rw [← e1, ← e2] at hz
  obtain ⟨h3, h4⟩ := (mem_glued_sigma x y _ _).1 hz
  have h5 : p'.1.1 ≤ 0 := mem_Iic.1 p'.1.2
  have h6 : 0 ≤ p.1.1 := mem_Ici.1 p.1.2
  let q : Zcyl (expProfile r) := (⟨p.1.1, h6, by linarith⟩, p.2)
  have e3 : ((⟨q.1.1 - expProfile r, mem_Iic.2 (sub_nonpos.2 q.1.2.2)⟩, q.2) : HalfN) = p' :=
    Prod.ext (Subtype.ext h3.symm) h4.symm
  refine ⟨q, Prod.ext e1 (Eq.trans ?_ e2)⟩
  exact congrArg (fun u => (sigmaN y u).1) e3

lemma continuous_cylPt (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) : Continuous (cylPt r x y) := by
  have h1 : Continuous fun q : Zcyl (expProfile r) => q.1.1 := continuous_subtype_val.comp
    continuous_fst
  refine Continuous.prodMk ?_ ?_
  · exact continuous_subtype_val.comp ((sigmaP x).continuous.comp
      ((h1.subtype_mk _).prodMk continuous_snd))
  · exact continuous_subtype_val.comp ((sigmaN y).continuous.comp
      (((h1.sub continuous_const).subtype_mk _).prodMk continuous_snd))

/-- The bijection underlying `gluedCyl`. -/
def cylEquiv (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) : Zcyl (expProfile r) ≃ glued r (ang x y) :=
  Equiv.ofBijective (fun q => ⟨cylPt r x y q, cylPt_mem r x y q⟩)
    ⟨fun _ _ h => cylPt_injective r x y (congrArg Subtype.val h), fun z =>
      (exists_cylPt z.2).imp fun _ h => Subtype.ext h⟩

/-- **The parametrization (B.11) of the glued surface**: for `a = r·[x̂, ŷ]`, `R = φ(r)`, the map
`(s,t) ↦ (σ⁺_x̂(s,t), σ⁻_ŷ(s-R,t))` is a homeomorphism `[0,R] × S¹ → Z_a`. -/
def gluedCyl (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) :
    Zcyl (expProfile r) ≃ₜ glued r (ang x y) :=
  Continuous.homeoOfEquivCompactToT2 (f := cylEquiv r x y)
    ((continuous_cylPt r x y).subtype_mk (cylPt_mem r x y))

@[simp] lemma coe_gluedCyl (r : ℝ) (x : D.X.Dec) (y : D.Y.Dec) (q : Zcyl (expProfile r)) :
    (gluedCyl r x y q).1 = cylPt r x y q := rfl

/-! ## 5. Transport to coordinates -/

/-- **`Z_a` in fixed polar coordinates.**  For `a = r·[x̂₀, (-ϑ) ∗ ŷ₀]`, `R = φ(r)`, the points
`σ⁺_x̂₀(s,t)` and `σ⁻_ŷ₀(s',t')` are identified if and only if `s' = s - R` and `t' = t - ϑ`. -/
theorem mem_glued_coord {r : ℝ} (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (ϑ : S1) (p : HalfP) (p' : HalfN) :
    ((sigmaP x₀ p).1, (sigmaN y₀ p').1) ∈ glued r (ang x₀ ((-ϑ) +ᵥ y₀)) ↔
      p'.1.1 = p.1.1 - expProfile r ∧ p'.2 = p.2 - ϑ := by
  have h : sigmaN y₀ p' = sigmaN ((-ϑ) +ᵥ y₀) (turnN ϑ p') := by
    rw [sigmaN_vadd]
    congr 1
    exact Prod.ext rfl (by simp)
  rw [h, mem_glued_sigma, turnN_fst, turnN_snd, eq_sub_iff_add_eq (a := p'.2)]

/-- The profile `φ(r) = e^{1/r} - e` is injective on `r > 0`. -/
lemma profile_injOn : InjOn expProfile (Ioi 0) := by
  intro r _ r' _ h
  have : Real.exp r⁻¹ = Real.exp r'⁻¹ := by unfold expProfile at h; linarith
  exact inv_injective (Real.exp_injective this)

lemma profile_nonneg {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : 0 ≤ expProfile r := by
  unfold expProfile
  exact sub_nonneg.2 (Real.exp_le_exp.2 ((one_le_inv₀ h0).2 h1))

/-- **`Z_a = Z_b` only if `a = b`** (Definition B.1), for non-zero gluing parameters. -/
theorem glued_injective {r r' : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (h0' : 0 < r') {α α' : D.Angle}
    (h : glued r α = glued r' α') : r = r' ∧ α = α' := by
  induction α using Angle.ind with | h x y =>
  obtain ⟨y', rfl, -⟩ := existsUnique_ang x α'
  obtain ⟨θ, rfl⟩ : ∃ θ : S1, (-θ) +ᵥ y = y' := ⟨-(y' -ᵥ y), by rw [neg_neg, vsub_vadd]⟩
  have hR := profile_nonneg h0 h1
  have h2 : ((sigmaP x (⟨0, self_mem_Ici⟩, 0)).1,
      (sigmaN y (⟨-expProfile r, mem_Iic.2 (neg_nonpos.2 hR)⟩, 0)).1) ∈ glued r (ang x y) :=
    (mem_glued_sigma x y _ _).2 ⟨by simp, rfl⟩
  rw [h, mem_glued_coord] at h2
  obtain ⟨h3, h4⟩ := h2
  simp only [zero_sub, neg_inj] at h3 h4
  refine ⟨profile_injOn h0 h0' h3, ?_⟩
  rw [neg_eq_zero.1 h4.symm, neg_zero, zero_vadd]

/-- The surface `Z_a` for a natural gluing parameter `a = r·[x̂, ŷ]`, `a ≠ 0`; the definition (B.6) does
not apply to `a = 0`, where `Z_0` is the disk pair itself, and this set is empty. -/
def Z : D.GluePar → Set (D.X.Pt × D.Y.Pt) :=
  Quotient.lift (s := D.gluePairSetoid) (fun p => {z | (p.1 : ℝ) ≠ 0 ∧ z ∈ glued p.1 p.2}) (by
    rintro ⟨r, α⟩ ⟨r', α'⟩ ⟨h1, h2⟩
    change r = r' at h1
    subst h1
    ext z
    refine and_congr_right fun h0 => ?_
    rw [show α = α' from h2.resolve_left h0])

lemma Z_mk {r : Ico (0 : ℝ) (1 / 4)} (hr : (r : ℝ) ≠ 0) (α : D.Angle) :
    Z (GluePar.mk r α) = glued r α := by
  ext z; exact and_iff_right hr

/-- The angle of a gluing parameter `a ≠ 0` with coordinate `w = |a|e^{-2πiϑ}` is
`[x̂₀, (-ϑ) ∗ ŷ₀]`. -/
lemma mk_eq_of_coord (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : D.GluePar)
    (h0 : 0 ≤ ‖GluePar.coord x₀ y₀ a‖ ∧ ‖GluePar.coord x₀ y₀ a‖ < 1 / 4) :
    a = GluePar.mk ⟨‖GluePar.coord x₀ y₀ a‖, h0⟩
      (ang x₀ ((-(glTwist (GluePar.coord x₀ y₀ a) : S1)) +ᵥ y₀)) := by
  refine (GluePar.chart x₀ y₀).injective (Subtype.ext ?_)
  rw [GluePar.coe_chart, GluePar.coe_chart, GluePar.coord_mk, angleEquiv_ang, vsub_self, vadd_vsub,
    zero_add]
  conv_lhs => rw [glTwist_spec (GluePar.coord x₀ y₀ a)]
  congr 1
  rw [← AddCircle.coe_neg, cis_coe]
  congr 1; push_cast; ring

/-- **The gluing in the coordinates `σ⁺_x̂₀`, `σ⁻_ŷ₀` is the one of `GWMemoir.Neck`**: if `w ≠ 0` is the
coordinate of `a` in the chart of `(x̂₀, ŷ₀)`, then `Z_a` consists of the pairs
`(σ⁺_x̂₀(s,t), σ⁻_ŷ₀(s',t'))` with `(s',t') = (s - R, t - ϑ)`, `R = φ(|w|)`, `w = |w|e^{-2πiϑ}`. -/
theorem mem_Z_iff_sh (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : D.GluePar)
    (ha : GluePar.coord x₀ y₀ a ≠ 0) (p : HalfP) (p' : HalfN) :
    ((sigmaP x₀ p).1, (sigmaN y₀ p').1) ∈ Z a ↔
      ((p'.1.1, p'.2) : ℝ × S1) =
        sh (glLength (GluePar.coord x₀ y₀ a)) (glTwist (GluePar.coord x₀ y₀ a)) (p.1.1, p.2) := by
  have hlt : ‖GluePar.coord x₀ y₀ a‖ < 1 / 4 :=
    mem_ball_zero_iff.1 (GluePar.chart x₀ y₀ a).2
  have h := mk_eq_of_coord x₀ y₀ a ⟨norm_nonneg _, hlt⟩
  generalize GluePar.coord x₀ y₀ a = w at *
  subst h
  rw [Z_mk (norm_ne_zero_iff.2 ha), mem_glued_coord, sh, Prod.ext_iff]
  rfl

/-! ## 6. The automorphism group -/

variable (D) in
/-- **The automorphism group of the ordered disk pair**: pairs of biholomorphic maps
`(D_x, x) → (D_x, x)`, `(D_y, y) → (D_y, y)`. -/
abbrev Aut := D.X.Aut × D.Y.Aut

/-- **The automorphism group is `S¹ × S¹`**, by `(θ, θ') ↦ (R_θ, R_θ')`. -/
def autEquiv : Multiplicative S1 × Multiplicative S1 ≃* D.Aut := rotEquiv.prodCongr rotEquiv

variable (D) in
/-- The automorphism `(R_θ, R_θ')`. -/
def rot₂ (θ θ' : S1) : D.Aut := (rot θ, rot θ')

lemma autEquiv_apply (θ θ' : S1) :
    autEquiv (D := D) (Multiplicative.ofAdd θ, Multiplicative.ofAdd θ') = D.rot₂ θ θ' := rfl

lemma exists_rot₂_eq (g : D.Aut) : ∃ θ θ' : S1, D.rot₂ θ θ' = g := by
  obtain ⟨θ, h⟩ := exists_rot_eq g.1
  obtain ⟨θ', h'⟩ := exists_rot_eq g.2
  exact ⟨θ, θ', Prod.ext h h'⟩

/-- The angle `g·[x̂, ŷ] = [Tg·x̂, Tg·ŷ]`. -/
def Angle.push (g : D.Aut) : D.Angle → D.Angle :=
  Quotient.lift (s := D.angleSetoid) (fun p => ang (g.1 • p.1) (g.2 • p.2)) (by
    rintro p _ ⟨θ, rfl⟩
    rw [smul_vadd_comm, smul_vadd_comm, ang_vadd])

/-- **The action of the automorphism group on natural angles**, `g·[x̂, ŷ] = [Tg·x̂, Tg·ŷ]`. -/
instance : MulAction D.Aut D.Angle where
  smul := Angle.push
  one_smul α := by
    induction α using Angle.ind with | h x y =>
    change ang ((1 : D.X.Aut) • x) ((1 : D.Y.Aut) • y) = _
    rw [one_smul, one_smul]
  mul_smul g g' α := by
    induction α using Angle.ind with | h x y =>
    change ang ((g.1 * g'.1) • x) ((g.2 * g'.2) • y) = ang (g.1 • g'.1 • x) (g.2 • g'.2 • y)
    rw [mul_smul, mul_smul]

@[simp] lemma smul_ang (g : D.Aut) (x : D.X.Dec) (y : D.Y.Dec) :
    g • ang x y = ang (g.1 • x) (g.2 • y) := rfl

/-- `(R_θ, R_θ')` adds `θ + θ'` to an angle. -/
lemma angleEquiv_rot₂ (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (θ θ' : S1) (α : D.Angle) :
    angleEquiv x₀ y₀ (D.rot₂ θ θ' • α) = angleEquiv x₀ y₀ α + (θ + θ') := by
  induction α using Angle.ind with | h x y =>
  change angleEquiv x₀ y₀ (ang ((rot θ : D.X.Aut) • x) ((rot θ' : D.Y.Aut) • y)) = _
  rw [rot_smul, rot_smul, angleEquiv_ang, angleEquiv_ang, vadd_vsub_assoc, vadd_vsub_assoc]
  abel

/-- **`g(Z_a) = Z_{g·a}`**: an automorphism of the disk pair maps the glued surface for `r·[x̂, ŷ]`
onto the one for `r·[Tg·x̂, Tg·ŷ]`. -/
theorem image_glued (g : D.Aut) (r : ℝ) (α : D.Angle) :
    Prod.map g.1.1 g.2.1 '' glued r α = glued r (g • α) := by
  induction α using Angle.ind with | h x y =>
  have key : ∀ z, Prod.map g.1.1 g.2.1 z ∈ glued r (g • ang x y) ↔ z ∈ glued r (ang x y) := by
    intro z
    rw [smul_ang, mem_glued_ang, mem_glued_ang]
    change (D.X.h (g.1 • x) (g.1.1 z.1) : ℂ) * D.Y.h (g.2 • y) (g.2.1 z.2) = _ ↔ _
    rw [h_smul, h_smul]
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (key z).2 hz
  · intro hz
    have e : Prod.map g.1.1 g.2.1 (g.1.1.symm z.1, g.2.1.symm z.2) = z := by simp
    exact ⟨_, (key _).1 (by rw [e]; exact hz), e⟩

end DiskPair

end SFT
