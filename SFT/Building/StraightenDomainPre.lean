import SFT.Building.StraightenDomainInverse

/-!
# The maps from a noded surface onto the members of a uniformizing family, for varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19.

Notation as in `StraightenDomainGerm.lean`: `h_x = G_x((τ, v), z_x)` are coordinates at the nodal points `x` of `S` which depend on finitely many parameters.  For `y = (τ, (a, v))` near `(τ₀, 0)` the
member `α_{(a, v)}` of the uniformizing family is glued from `(S, j(v'))` with the coordinates `h_x` for `(τ, v')`, for a unique `(b, v') = N(y)` near `0`.  This file contains the maps
`ϑ_y : S → α_{(a, v)}` and their properties at one parameter.

* `NodalDiscs.coord`, `NodalDiscs.Rel`, `NodalDiscs.dom`: the coordinates `h_x`, the identification `h_x h_{x'} = c(b_x)` of the annuli, and the part of `S` which is used.
* `PreGluing`, `exists_preGluing`: the germ of `exists_discGerm` with the inverse of `exists_discInverse`.
* `PreGluing.map`: the maps `ϑ_y`; `map_eq_iff`, `map_surj`, `intertwines_map`: `ϑ_y` is onto, holomorphic for `j(v')`, and identifies exactly the points in the annuli; `map_ident`: it is the
  projection for `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. The coordinates and the identification -/

namespace NodalDiscs

section Rel

variable {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} (B : NodalDiscs X W O)

variable (𝒟) in
/-- **The coordinate `h_x(p) = G_x(w, z_x(p))`.** -/
def coord (w : W) (x : nodalPts X) (p : X.S) : ℂ := (B.Γ x).G (w, 𝒟.chart x p)

variable (𝒟) in
/-- **The identification at the nodal point `x`**, for the coordinates `h_x`, the gluing parameter `b` and the radius `r`: `|h_x(p)|, |h_{x'}(q)| < r`, `h_x(p) h_{x'}(q) = c(b_x)`; `x'` is the
partner of `x`. -/
def Rel (r : ℝ) (b : X.nodes → ℂ) (w : W) (x : nodalPts X) (p q : X.S) : Prop :=
  b (nodeOf x) ≠ 0 ∧ (p ∈ 𝒟.disk x 1 ∧ ‖B.coord 𝒟 w x p‖ < r) ∧ (q ∈ 𝒟.disk (partner x) 1 ∧ ‖B.coord 𝒟 w (partner x) q‖ < r) ∧
    B.coord 𝒟 w x p * B.coord 𝒟 w (partner x) q = gluingConst (b (nodeOf x))

variable (𝒟) in
/-- **The part of `S` which is used**: the disks `|h_x| ≤ |c(b_x)| / r` are removed. -/
def dom (r : ℝ) (b : X.nodes → ℂ) (w : W) : Set X.S := {p | ∀ x, b (nodeOf x) ≠ 0 → p ∈ 𝒟.disk x 1 → ‖gluingConst (b (nodeOf x))‖ < r * ‖B.coord 𝒟 w x p‖}

variable {w : W} {p : X.S} {x : nodalPts X} {hO : IsOpen O}

lemma chart_diffeo (hw : w ∈ O) (hp : p ∈ 𝒟.disk x 1) : 𝒟.chart x (B.diffeo 𝒟 hO w p) = B.coord 𝒟 w x p := by
  rw [B.diffeo_apply hw, B.move_of_mem (disk_subset_cdisk _ _ hp), chart_pt ((B.Γ x).norm_le_one hw hp.2.le)]; rfl

lemma move_mem_disk (hw : w ∈ O) (hp : p ∈ 𝒟.disk x 1) : B.move 𝒟 w p ∈ 𝒟.disk x 1 := by
  rw [B.move_of_mem (disk_subset_cdisk _ _ hp)]
  exact pt_mem_disk ((B.Γ x).norm_le_one hw hp.2.le) ((B.Γ x).norm_lt_one hw hp.2)

lemma diffeo_mem_disk (hw : w ∈ O) : B.diffeo 𝒟 hO w p ∈ 𝒟.disk x 1 ↔ p ∈ 𝒟.disk x 1 := by
  rw [B.diffeo_apply hw]
  refine ⟨fun h => ?_, B.move_mem_disk hw⟩
  have := B.symm.move_mem_disk hw h
  rwa [B.symm_move_move hw] at this

lemma mul_lt_one_iff {l : SphereScale} {t : ℝ} : l.1 * t < 1 ↔ t < (l.1)⁻¹ := by
  rw [← mul_one (l.1)⁻¹, lt_inv_mul_iff₀ l.pos]

/-- `ψ_w(p)` lies in the disk of the smaller radius if and only if `|h_x(p)| < 1/l`. -/
lemma diffeo_mem_inner_disk (hw : w ∈ O) {l : SphereScale} : B.diffeo 𝒟 hO w p ∈ (inner 𝒟 l).disk x 1 ↔ p ∈ 𝒟.disk x 1 ∧ ‖B.coord 𝒟 w x p‖ < (l.1)⁻¹ := by
  rw [inner_disk, mem_shrink_disk]
  constructor
  · intro h
    have h1 : B.diffeo 𝒟 hO w p ∈ 𝒟.disk x 1 := ⟨h.1, by nlinarith [norm_nonneg (𝒟.chart x (B.diffeo 𝒟 hO w p)), l.2, h.2]⟩
    have h2 := (B.diffeo_mem_disk hw).1 h1
    refine ⟨h2, ?_⟩
    rw [← B.chart_diffeo (hO := hO) hw h2]
    exact mul_lt_one_iff.1 h.2
  · rintro ⟨h1, h2⟩
    refine ⟨((B.diffeo_mem_disk hw).2 h1).1, ?_⟩
    rw [B.chart_diffeo hw h1]
    exact mul_lt_one_iff.2 h2

variable {l : SphereScale} {c : PlumbingPar X} {b : X.nodes → ℂ} (hc : ∀ x, c.at' x = (l.1 : ℂ) ^ 2 * gluingConst (b (nodeOf x)))
include hc

lemma at_ne_zero_iff : c.at' x ≠ 0 ↔ b (nodeOf x) ≠ 0 := by
  rw [hc, Ne, mul_eq_zero, or_iff_right (pow_ne_zero 2 l.ne_zero), gluingConst_eq_zero_iff]

/-- **The gluing relation of the smaller disks is the identification for the coordinates `h_x`.** -/
lemma relAt_iff (hw : w ∈ O) {q : X.S} : (inner 𝒟 l).RelAt c x (B.diffeo 𝒟 hO w p) (B.diffeo 𝒟 hO w q) ↔ B.Rel 𝒟 (l.1)⁻¹ b w x p q := by
  have key : p ∈ 𝒟.disk x 1 → q ∈ 𝒟.disk (partner x) 1 →
      ((inner 𝒟 l).chart x (B.diffeo 𝒟 hO w p) * (inner 𝒟 l).chart (partner x) (B.diffeo 𝒟 hO w q) = c.at' x ↔ B.coord 𝒟 w x p * B.coord 𝒟 w (partner x) q = gluingConst (b (nodeOf x))) := fun h1 h2 => by
    rw [inner_chart, inner_chart, B.chart_diffeo hw h1, B.chart_diffeo hw h2, hc,
      show (l.1 : ℂ) * B.coord 𝒟 w x p * (l.1 * B.coord 𝒟 w (partner x) q) = (l.1 : ℂ) ^ 2 * (B.coord 𝒟 w x p * B.coord 𝒟 w (partner x) q) by ring]
    exact (mul_right_injective₀ (pow_ne_zero 2 l.ne_zero)).eq_iff
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h2' := (B.diffeo_mem_inner_disk hw).1 h2
    have h3' := (B.diffeo_mem_inner_disk hw).1 h3
    exact ⟨(at_ne_zero_iff hc).1 h1, h2', h3', (key h2'.1 h3'.1).1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(at_ne_zero_iff hc).2 h1, (B.diffeo_mem_inner_disk hw).2 h2, (B.diffeo_mem_inner_disk hw).2 h3, (key h2.1 h3.1).2 h4⟩

lemma mem_dom_iff_dom (hw : w ∈ O) : B.diffeo 𝒟 hO w p ∈ (inner 𝒟 l).dom c ↔ p ∈ B.dom 𝒟 (l.1)⁻¹ b w := by
  refine forall_congr' fun x => ?_
  rw [at_ne_zero_iff hc]
  refine imp_congr_right fun _ => ?_
  have hn : ‖c.at' x‖ = l.1 ^ 2 * ‖gluingConst (b (nodeOf x))‖ := by
    rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l.pos]
  have hl := l.pos
  have key : p ∈ 𝒟.disk x 1 → (‖(inner 𝒟 l).chart x (B.diffeo 𝒟 hO w p)‖ ≤ ‖c.at' x‖ ↔ ¬ ‖gluingConst (b (nodeOf x))‖ < (l.1)⁻¹ * ‖B.coord 𝒟 w x p‖) := fun h1 => by
    rw [inner_chart, B.chart_diffeo hw h1, l.norm_mul, hn, not_lt, inv_mul_le_iff₀ hl, pow_two, mul_assoc, mul_le_mul_iff_right₀ hl]
  constructor
  · intro h h1
    by_contra h2
    refine h ?_
    rw [inner_cdisk (c.norm_lt x).le]
    have h3 := (key h1).2 h2
    rw [inner_chart, l.norm_mul] at h3
    exact mem_shrink_cdisk.2 ⟨((B.diffeo_mem_disk (hO := hO) hw).2 h1).1, h3⟩
  · intro h h1
    have h2 : p ∈ 𝒟.disk x 1 := (B.diffeo_mem_disk hw).1 (inner_cdisk_subset x (cdisk_mono (c.norm_lt x).le h1))
    exact (key h2).1 h1.2 (h h2)

end Rel

end NodalDiscs

/-! ## 2. The maps -/

theorem _root_.GWMemoir.General.SmoothInto.comp_map {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] {τ : W → DomainPar 𝒟' I} {g : W' → W} {w : W'} (h : SmoothInto τ (g w)) (hg : ContDiffAt ℝ ∞ g w) : SmoothInto (fun w => τ (g w)) w :=
  ⟨h.par.comp w hg, SmoothFamilyAt.comp (τ := g) h.cpx hg, fun i => ContMDiffAt.comp w (h.points i) hg.contMDiffAt⟩

section Pre

variable {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} (hO : IsOpen O) (B : NodalDiscs α.X (P × F.𝔡.E) O)

/-- The germ of isomorphisms for the coordinates `h_x` near `(τ₀, 0)`, with the inverse of the parameters. -/
structure PreGluing (τ₀ : P) where
  l : SphereScale
  good : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), DiscGood F hO B l y
  μ : DomainPar (inner F.𝒟 l) α.marks → F.O
  f : ∀ t : DomainPar (inner F.𝒟 l) α.marks, (inner F.𝒟 l).Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))
  germ : ∀ᶠ t in 𝓝 (discPar F hO B l (τ₀, 0)), IsSmoothGermAt .exponential (markLabel α) F μ f t
  low : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → (μ (discPar F hO B l y)).1 = y.2 ∧
    ∀ p, f (discPar F hO B l y) ((inner F.𝒟 l).proj (GluingProfile.exponential.par (discPar F hO B l y).1) p) =
      F.𝒟.proj (F.c .exponential (μ (discPar F hO B l y))) ((B.diffeo F.𝒟 hO (discW F y)).symm p)
  /-- the inverse of the parameters -/
  N : P × F.Param → F.Param
  smooth : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ N y
  N_zero : N (τ₀, 0) = 0
  right : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), (μ (discPar F hO B l (y.1, N y))).1 = y.2
  left : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), N (y.1, (μ (discPar F hO B l y)).1) = y.2
  zero_iff : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, (N y).1 e = 0 ↔ y.2.1 e = 0

variable {F} in
theorem exists_preGluing (hF : IsUniformizing .exponential F) {τ₀ : P} (h₀ : (τ₀, (0 : F.𝔡.E)) ∈ O) : Nonempty (PreGluing F hO B τ₀) := by
  obtain ⟨l₀, h1⟩ := eventually_discGood F hO B h₀
  let l : SphereScale := ⟨max l₀ 2, le_max_right _ _⟩
  have hl := h1 l (le_max_left _ _)
  obtain ⟨μ, f, h2, h3⟩ := exists_discGerm hF hl
  obtain ⟨N, a1, a2, a3, a4, a5⟩ := exists_discInverse hl h2 h3
  exact ⟨⟨l, hl, μ, f, h2, h3, N, a1, a2, a3, a4, a5⟩⟩

namespace PreGluing

variable {F hO B} {τ₀ : P} (S : PreGluing F hO B τ₀)

/-- The radius `1/l`. -/
def r : ℝ := (S.l.1)⁻¹

lemma r_pos : 0 < S.r := inv_pos.2 S.l.pos

lemma r_lt : S.r < 1 := inv_lt_one_of_one_lt₀ (by have := S.l.2; linarith)

/-- `(τ, N(y))`. -/
def n (y : P × F.Param) : P × F.Param := (y.1, S.N y)

lemma n_zero : S.n (τ₀, 0) = (τ₀, 0) := Prod.ext rfl S.N_zero

lemma contDiffAt_n : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ S.n y := S.smooth.mono fun _ h => contDiffAt_fst.prodMk h

lemma tendsto_n : Tendsto S.n (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
  have := S.contDiffAt_n.self_of_nhds.continuousAt.tendsto
  rwa [S.n_zero] at this

/-- The parameter `(b, (ψ_w)_* j(v'), M)`, `(b, v') = N(y)`. -/
def t (y : P × F.Param) : DomainPar (inner F.𝒟 S.l) α.marks := discPar F hO B S.l (S.n y)

/-- The parameter `(τ, v')` of the coordinates. -/
def w (y : P × F.Param) : P × F.𝔡.E := (y.1, (S.N y).2)

/-- The parameter of the target. -/
def o (y : P × F.Param) : F.O := S.μ (S.t y)

/-- The gluing parameters `b` for the coordinates `h_x`: `c(b_x) = c(N(y)_x) / l²`. -/
def b (y : P × F.Param) (e : α.X.nodes) : ℂ := mulPar ((S.N y).1 e, ((S.l.1 : ℂ) ^ 2)⁻¹)

/-- **The map `ϑ_y : S → α_{(a, v)}`**, `y = (τ, (a, v))`. -/
def map (y : P × F.Param) (p : α.X.S) : F.𝒟.Glued (F.c .exponential (S.o y)) :=
  S.f (S.t y) ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) (B.diffeo F.𝒟 hO (S.w y) p))

/-- The conditions on `y`; they hold near `(τ₀, 0)`. -/
structure Good (y : P × F.Param) : Prop where
  good : DiscGood F hO B S.l (S.n y)
  germ : IsSmoothGermAt .exponential (markLabel α) F S.μ S.f (S.t y)
  low : (S.N y).1 = 0 → (S.o y).1 = S.N y ∧
    ∀ p, S.f (S.t y) ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) p) = F.𝒟.proj (F.c .exponential (S.o y)) ((B.diffeo F.𝒟 hO (S.w y)).symm p)
  o_val : (S.o y).1 = y.2
  zero_iff : ∀ e, (S.N y).1 e = 0 ↔ y.2.1 e = 0

theorem eventually_smoothInto : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), SmoothInto S.t y := by
  filter_upwards [S.tendsto_n.eventually S.good.eventually_nhds, S.contDiffAt_n] with y a1 a2 using (smoothInto_discPar a1).comp_map a2

lemma t_zero : S.t (τ₀, 0) = discPar F hO B S.l (τ₀, 0) := congrArg (discPar F hO B S.l) S.n_zero

theorem eventually_good : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), S.Good y := by
  have h1 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), IsSmoothGermAt .exponential (markLabel α) F S.μ S.f (S.t y) :=
    S.eventually_smoothInto.self_of_nhds.continuousAt.eventually (by rw [S.t_zero]; exact S.germ)
  filter_upwards [S.tendsto_n.eventually S.good, h1, S.tendsto_n.eventually S.low, S.right, S.zero_iff] with y a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩

variable {S} {y : P × F.Param}

namespace Good

variable (h : S.Good y)
include h

lemma par_at (x : nodalPts α.X) : (GluingProfile.exponential.par (S.t y).1).at' x = gluingConst ((S.N y).1 (nodeOf x)) := discPar_at h.good x

lemma norm_lt (e : α.X.nodes) : ‖gluingConst ((S.N y).1 e) * ((S.l.1 : ℂ) ^ 2)⁻¹‖ < 1 := by
  obtain ⟨x, rfl⟩ := exists_nodeOf e
  have h1 := (GluingProfile.exponential.par (S.t y).1).norm_lt x
  rw [h.par_at] at h1
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.l.pos]
  have h2 : 1 ≤ S.l.1 ^ 2 := by nlinarith [S.l.2]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 (inv_le_one_of_one_le₀ h2)

lemma const_b (e : α.X.nodes) : gluingConst (S.b y e) = gluingConst ((S.N y).1 e) * ((S.l.1 : ℂ) ^ 2)⁻¹ :=
  gluingConst_mulPar (inv_ne_zero (pow_ne_zero 2 S.l.ne_zero)) (h.norm_lt e)

lemma par_at_b (x : nodalPts α.X) : (GluingProfile.exponential.par (S.t y).1).at' x = (S.l.1 : ℂ) ^ 2 * gluingConst (S.b y (nodeOf x)) := by
  rw [h.par_at, h.const_b, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 S.l.ne_zero), mul_one]

lemma b_eq_zero_iff (e : α.X.nodes) : S.b y e = 0 ↔ y.2.1 e = 0 :=
  (mulPar_eq_zero_iff (inv_ne_zero (pow_ne_zero 2 S.l.ne_zero)) (h.norm_lt e)).trans (h.zero_iff e)

lemma const_b_lt (e : α.X.nodes) : ‖gluingConst (S.b y e)‖ < S.r ^ 2 := by
  obtain ⟨x, rfl⟩ := exists_nodeOf e
  have h1 := (GluingProfile.exponential.par (S.t y).1).norm_lt x
  have hl := S.l.pos
  rw [h.par_at_b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl] at h1
  rw [r, inv_pow, ← mul_one (S.l.1 ^ 2)⁻¹, lt_inv_mul_iff₀ (by positivity)]
  exact h1

lemma mem_dom {p : α.X.S} : B.diffeo F.𝒟 hO (S.w y) p ∈ (inner F.𝒟 S.l).dom (GluingProfile.exponential.par (S.t y).1) ↔ p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) :=
  B.mem_dom_iff_dom h.par_at_b h.good.memW

lemma injective : Injective (S.f (S.t y)) := by
  obtain ⟨φ, hφ⟩ := h.germ.iso
  exact fun ζ ζ' h' => φ.φ.injective ((hφ ζ).trans (h'.trans (hφ ζ').symm))

/-- **`ϑ_y` identifies exactly the points in the annuli.** -/
theorem map_eq_iff {p q : α.X.S} (hp : p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y)) (hq : q ∈ B.dom F.𝒟 S.r (S.b y) (S.w y)) :
    S.map y p = S.map y q ↔ p = q ∨ ∃ x, B.Rel F.𝒟 S.r (S.b y) (S.w y) x p q := by
  refine h.injective.eq_iff.trans ((proj_eq_iff (h.mem_dom.2 hp) (h.mem_dom.2 hq)).trans (or_congr (B.diffeo F.𝒟 hO (S.w y)).injective.eq_iff ?_))
  exact exists_congr fun x => B.relAt_iff h.par_at_b h.good.memW

/-- **`ϑ_y` is onto.** -/
theorem map_surj (ζ : F.𝒟.Glued (F.c .exponential (S.o y))) : ∃ p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y), S.map y p = ζ := by
  obtain ⟨φ, hφ⟩ := h.germ.iso
  obtain ⟨ξ, hξ⟩ := φ.φ.surjective ζ
  obtain ⟨q, hq, rfl⟩ := GluingRel.exists_rep (G := (inner F.𝒟 S.l).plumb (GluingProfile.exponential.par (S.t y).1)) ξ
  have h1 : B.diffeo F.𝒟 hO (S.w y) ((B.diffeo F.𝒟 hO (S.w y)).symm q) = q := Diffeomorph.apply_symm_apply _ _
  refine ⟨(B.diffeo F.𝒟 hO (S.w y)).symm q, h.mem_dom.1 (by rw [h1]; exact hq), ?_⟩
  exact (congrArg (fun q => S.f (S.t y) ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) q)) h1).trans ((hφ _).symm.trans hξ)

/-- **`ϑ_y` is holomorphic** for the structure `j(v')`. -/
theorem intertwines_map {p : α.X.S} (hp : p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y)) : Intertwines (F.𝔡.j (S.N y).2) (F.surf .exponential (S.o y)).X.j (S.map y) p := by
  obtain ⟨φ, hφ⟩ := h.germ.iso
  have e1 : (S.t y).2.1.1 = discStr F hO B (S.n y) := congrArg (fun t : DomainPar (inner F.𝒟 S.l) α.marks => t.2.1.1) (discPar_eq h.good)
  have h1 : Intertwines (F.𝔡.j (S.N y).2) (S.t y).2.1.1 (B.diffeo F.𝒟 hO (S.w y)) p := by rw [e1]; exact B.intertwines_diffeo (F.𝔡.j (S.N y).2) p
  have h2 := intertwines_proj (S.t y).2.1.2 (h.mem_dom.2 hp)
  have h3 : Intertwines (domSurf .exponential (markLabel α) (S.t y)).X.j (F.surf .exponential (S.o y)).X.j φ.φ
      ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) (B.diffeo F.𝒟 hO (S.w y) p)) :=
    ⟨_, ((φ.φ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt, fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (φ.1.holo _)⟩
  have h4 := Intertwines.comp (θ := fun z => (inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) (B.diffeo F.𝒟 hO (S.w y) z)) h3 (h2.comp h1)
  exact h4.congr (Eventually.of_forall fun q => (hφ _).symm)

/-- **For `a = 0`** the map `ϑ_y` is the projection, `N(y) = (0, v)`. -/
theorem map_ident (h0 : y.2.1 = 0) : S.N y = y.2 ∧ ∀ p, S.map y p = F.𝒟.proj (F.c .exponential (S.o y)) p := by
  have h1 : (S.N y).1 = 0 := funext fun e => (h.zero_iff e).2 (congrFun h0 e)
  obtain ⟨a1, a2⟩ := h.low h1
  exact ⟨a1.symm.trans h.o_val, fun p => (a2 _).trans (congrArg _ (Diffeomorph.symm_apply_apply _ _))⟩

lemma o_at (x : nodalPts α.X) : (F.c .exponential (S.o y)).at' x = gluingConst (y.2.1 (nodeOf x)) :=
  congrArg (fun o : F.Param => gluingConst (o.1 (nodeOf x))) h.o_val

end Good

end PreGluing

end Pre

end SFT
