import SFT.Perturbation.DecompositionSurface

/-!
# The coordinates of the members of the pieces at their free punctures

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `exists_diff_raw`: the changes of coordinates are holomorphic near `0`, on discs which do not depend on the member.
* `DiscsRead G`: near `0` the changes of the coordinates are `ζ exp G(τ, ζ)`.
* **`exists_rawCharts`**: charts `φ_e` with `IsRawCharts`; their classes are the coordinates `ζ exp(G(τ, ζ) + σ)`, if `ρ = e^{-σ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-- The inverse of the change of the coordinate. -/
def rawInv (Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (w : ∀ c, Λ × (X.𝓕.T.F c).𝔡.E) : RawEnd X.B → ℂ → ℂ
  | .inl x, z => ((D x.1).Γ' x.2).G (w x.1, z)
  | .inr y, z => (Γf' y.1.1 y.1.2).G (w y.1.1, z)

theorem DiscFamily.continuous_slice {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} (Γ : DiscFamily W O) {w : W} (hw : w ∈ O) : Continuous fun z => Γ.G (w, z) :=
  continuous_iff_continuousAt.2 fun z => (Γ.smooth w hw z).continuousAt.comp (f := fun z : ℂ => (w, z)) (Continuous.prodMk_right w).continuousAt

theorem PieceDiscs.rawInv (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {w : ∀ c, Λ × (X.𝓕.T.F c).𝔡.E} (hw : ∀ c, w c ∈ OΛ c) : ∀ x : RawEnd X.B, Continuous (rawInv Γf' D w x) ∧ (∀ ζ, rawInv Γf' D w x (rawMap Γf D w x ζ) = ζ) ∧ ∀ ζ, rawMap Γf D w x (Perturbation.rawInv Γf' D w x ζ) = ζ
  | .inl x => ⟨DiscFamily.continuous_slice _ (hw x.1), fun ζ => (D x.1).left x.2 _ (hw _) ζ, fun ζ => (D x.1).right x.2 _ (hw _) ζ⟩
  | .inr y => ⟨DiscFamily.continuous_slice _ (hw y.1.1), fun ζ => (h𝔇.inv y.1.1 y.1.2 _ (hw _) ζ).2, fun ζ => (h𝔇.inv y.1.1 y.1.2 _ (hw _) ζ).1⟩

/-- **The changes of coordinates are holomorphic near `0`.** -/
theorem exists_diff_raw (h𝔇 : PieceDiscs 𝔛 D Γf Γf') : ∃ r₀ > 0, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), (∀ c, rawPar S z c ∈ OΛ c) ∧ ∀ (x : RawEnd X.B) (ζ : ℂ), ‖rawMap Γf D (rawPar S z) x ζ‖ < r₀ → DifferentiableAt ℂ (rawMap Γf D (rawPar S z) x) ζ := by
  have hB := X.hB
  have hfE : Finite (RawEnd X.B) := by
    have : Finite (FreePunct X.B) := (hB.finite_neg.union hB.finite_pos).to_subtype
    infer_instance
  have hw₀ : ∀ c, (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) ∈ OΛ c := fun c => by
    have h2 := (S c).mem.self_of_nhds.1
    rwa [show (S c).v (τ₀, 0) = 0 from ((S c).ident.self_of_nhds rfl).2] at h2
  have one : ∀ x : RawEnd X.B, ∃ r₀ > 0, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ ζ, ‖rawMap Γf D (rawPar S z) x ζ‖ < r₀ → DifferentiableAt ℂ (rawMap Γf D (rawPar S z) x) ζ := by
    rintro (⟨c, x⟩ | y)
    · obtain ⟨r₀, h1, h2⟩ := DiscFamily.exists_holo (h𝔇.isOpen c) ((D c).left x) (hw₀ c)
      exact ⟨r₀, h1, (tendsto_rawPar S X.v₀ c).eventually h2⟩
    · obtain ⟨r₀, h1, h2⟩ := DiscFamily.exists_holo (Γ := Γf y.1.1 y.1.2) (Γ' := Γf' y.1.1 y.1.2) (h𝔇.isOpen y.1.1) (fun w hw z => (h𝔇.inv _ _ w hw z).2) (hw₀ y.1.1)
      exact ⟨r₀, h1, (tendsto_rawPar S X.v₀ y.1.1).eventually h2⟩
  choose r₀ h1 h2 using one
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ x, ρ ≤ r₀ x := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, ρ ≤ r₀ x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (h1 x)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [eventually_all.2 h2, eventually_all.2 fun c => (tendsto_rawPar S X.v₀ c).eventually ((h𝔇.isOpen c).mem_nhds (hw₀ c))] with z a b
  exact ⟨b, fun x ζ h => a x ζ (h.trans_le (hρr x))⟩

variable (𝔛 D Γf) in
/-- **Near `0` the changes of coordinates are `ζ exp G_y(τ, ζ)`** at the free punctures `y` of the pieces. -/
def DiscsRead (G : ∀ b, (NodedSurface.sigma (𝔛.Y' b)).S → Λ × ℂ → ℂ) : Prop :=
  ∃ r > 0, ∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y = x.pt → ∀ (τ : Λ) (w : ∀ c, Λ × (X.𝓕.T.F c).𝔡.E), (∀ c, w c ∈ OΛ c ∧ (w c).1 = τ) → ∀ ζ : ℂ, ‖ζ‖ ≤ r → rawMap Γf D w x ζ = ζ * Complex.exp (G b y (τ, ζ))

/-- **The charts exist**, and their germs are the given coordinates. -/
theorem exists_rawCharts (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {G : ∀ b, (NodedSurface.sigma (𝔛.Y' b)).S → Λ × ℂ → ℂ} (hG : DiscsRead 𝔛 D Γf G) : ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ σ : ℝ, Real.exp (-σ) ≤ ρ₀ → ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ q : ∀ b, (𝔛.fam b).Sp 0,
    ∃ φ, IsRawCharts Γf S (Real.exp (-σ)) z q φ ∧ ∀ w ∈ rawFree q, ∃ h : ((𝔛.fam w.1).surf (q w.1)).IsHolChart (φ w) w.2, CoordAt.ofChart h ∈ (𝔛.fam w.1).readDiscs (fun y p => G w.1 y p + σ) z.1 (q w.1) w.2 := by
  classical
  obtain ⟨r₀, hr₀, h1⟩ := exists_diff_raw S h𝔇
  obtain ⟨r₁, hr₁, hread⟩ := hG
  refine ⟨min 1 r₀, lt_min one_pos hr₀, min_le_left _ _, fun σ hσ => ?_⟩
  have hρ := Real.exp_pos (-σ)
  filter_upwards [h1] with z ⟨hO, h2⟩ q
  have hgm : ∀ x, IsDiscMap (rawMap Γf D (rawPar S z) x) := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv
  have ex : ∀ (b : K) (y : (NodedSurface.sigma (𝔛.Y' b)).S) (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos), ∃ x : RawEnd X.B, x.pt = 𝔛.e b y := fun b y hy => RawEnd.exists_pt (Or.inl (((𝔛.hR b).punct y).2 (mem_punct_of_free hy)))
  choose xo hxo using ex
  have ch : ∀ (b : K) (y : (NodedSurface.sigma (𝔛.Y' b)).S) (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos), ∃ φ : OpenPartialHomeomorph ((𝔛.fam b).surf (q b)).S ℂ, ((𝔛.fam b).surf (q b)).IsHolChart φ ((𝔛.fam b).pr (q b) y) ∧
      φ.source = {w | ∃ ζ, ‖rawMap Γf D (rawPar S z) (xo b y hy) ζ‖ < Real.exp (-σ) ∧ (𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.free y hy).symm ζ) = w} ∧
      (∀ ζ, ‖rawMap Γf D (rawPar S z) (xo b y hy) ζ‖ < Real.exp (-σ) → φ ((𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.free y hy).symm ζ)) = rawMap Γf D (rawPar S z) (xo b y hy) ζ / (Real.exp (-σ) : ℝ)) := fun b y hy => by
    obtain ⟨i1, i2, i3⟩ := h𝔇.rawInv hO (xo b y hy)
    obtain ⟨φ, a1, a2, a3, -⟩ := CenterFam.exists_scaledChart (A := 𝔛.fam b) (q b) hy hρ (hgm _).cont i1 i2 i3 (hgm _).zero fun ζ hζ => ⟨(hgm _).lt_of (hζ.trans_le (hσ.trans (min_le_left _ _))), h2 _ ζ (hζ.trans_le (hσ.trans (min_le_right _ _)))⟩
    exact ⟨φ, a1, a2, a3⟩
  choose φo c1 c2 c3 using ch
  have hinj : ∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ y' ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, (𝔛.fam b).pr (q b) y = (𝔛.fam b).pr (q b) y' → y = y' := fun b y hy y' hy' h =>
    MultiDisks.injOn_core _ (CenterFam.free_mem_core (A := 𝔛.fam b) hy (q b)) (CenterFam.free_mem_core (A := 𝔛.fam b) hy' (q b)) h
  let φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ := fun e =>
    if h : ∃ y : (NodedSurface.sigma (𝔛.Y' e.1)).S, ∃ _ : y ∈ (𝔛.C e.1).neg ∪ (𝔛.C e.1).pos, (𝔛.fam e.1).pr (q e.1) y = e.2 then φo e.1 h.choose h.choose_spec.choose else ((𝔛.fam e.1).surf (q e.1)).exists_isHolChart e.2 |>.choose
  have hφ : ∀ b y (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos), φ ⟨b, (𝔛.fam b).pr (q b) y⟩ = φo b y hy := fun b y hy => by
    have h : ∃ y' : (NodedSurface.sigma (𝔛.Y' b)).S, ∃ _ : y' ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, (𝔛.fam b).pr (q b) y' = (𝔛.fam b).pr (q b) y := ⟨y, hy, rfl⟩
    have h3 : φ ⟨b, (𝔛.fam b).pr (q b) y⟩ = φo b h.choose h.choose_spec.choose := dif_pos h
    rw [h3]
    have key : ∀ y' (hy' : y' ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos), y' = y → φo b y' hy' = φo b y hy := by rintro _ _ rfl; rfl
    exact key _ _ (hinj b _ h.choose_spec.choose _ hy h.choose_spec.choose_spec)
  have hx : ∀ b y (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt → xo b y hy = x := fun b y hy x hx => RawEnd.pt_injective X.hB ((hxo b y hy).trans hx)
  refine ⟨φ, fun b y hy x hxy => ?_, ?_⟩
  · rw [hφ b y hy, ← hx b y hy x hxy]
    exact ⟨c1 b y hy, c2 b y hy, c3 b y hy⟩
  · rintro _ ⟨b, y, hy, rfl⟩
    have hh : ((𝔛.fam b).surf (q b)).IsHolChart (φ ⟨b, (𝔛.fam b).pr (q b) y⟩) ((𝔛.fam b).pr (q b) y) := (hφ b y hy).symm ▸ c1 b y hy
    refine ⟨hh, fun y' hy' he => ?_⟩
    have e1 : y = y' := (hinj b y' hy' y hy he).symm
    subst e1
    have hf := (𝔛.𝓕' b).𝔅.free_hol y hy
    have t1 := tendsto_chart hf
    have t2 : Tendsto (fun ζ => ‖rawMap Γf D (rawPar S z) (xo b y hy) ζ‖) (𝓝 0) (𝓝 0) := by
      have := (hgm (xo b y hy)).cont.norm.tendsto 0
      rwa [(hgm (xo b y hy)).zero, norm_zero] at this
    filter_upwards [eventually_left_inv hf, t1.eventually (t2.eventually (gt_mem_nhds hρ)), t1.eventually (closedBall_mem_nhds (0 : ℂ) hr₁)] with u a1 a2 a3
    change φ ⟨b, (𝔛.fam b).pr (q b) y⟩ ((𝔛.fam b).pr (q b) u) = _
    rw [hφ b y hy]
    have a4 := c3 b y hy _ a2
    rw [a1] at a4
    refine a4.trans ?_
    rw [hread b y hy _ (hxo b y hy).symm z.1 (rawPar S z) (fun c => ⟨hO c, rfl⟩) _ (mem_closedBall_zero_iff.1 a3), Complex.exp_add, mul_div_assoc]
    congr 1
    rw [div_eq_mul_inv]
    congr 1
    rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, Complex.ofReal_exp]

end SFT.Perturbation
