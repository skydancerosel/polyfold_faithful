import SFT.Compactness.InsertForms

/-!
# The data at the special points after the insertion of a trivial cylinder

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  The kinds, constants and angles at the nodal points of the surface with an attached sphere.  The proofs are ours.

* `exists_old_disc`, `toY_old`: old nodal points which are not glued.
* **`NodeForms.attach`**: the forms at the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {M : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N : ℕ} {Φ : Q → RN N} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S]

variable (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} (l : SphereScale) (hx : AttachDisk D.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
  (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

local notation "𝒢" => GluedSeq.attach D l hx hk r hr hr2 hc hr0 har

/-! ## 1. Old nodal points which are not glued -/

/-- The disc at an old nodal point `y ≠ x`. -/
theorem attachDisk_old {y : nodalPts D.X} (hy : y.1 ≠ x) : AttachDisk (𝒢).𝒟 (Sum.inl y.1 : D.X.S ⊕ S2) (chartInl (D.𝒟.chart y)) := by
  have h1 : (𝒢).𝒟.chart (nodeOld x y) = chartInl (D.𝒟.chart y) := attachChart_old_ne _ _ _ _ hy
  have h3 := attachDisk_nodal (𝒟 := (𝒢).𝒟) (nodeOld x y)
  rw [h1] at h3; exact nodeOld_of_ne hy ▸ h3

/-- The disc at an old nodal point which is not glued is the old disc, up to a positive factor. -/
theorem exists_old_disc {n : ℕ} {y : nodalPts D.X} (h0 : (D.c n).at' y = 0) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, (𝒢).toY n (((𝒢).𝒟.chart (nodeOld x y)).symm z) = D.toY n ((D.𝒟.chart y).symm (s * z)) := by
  by_cases hy : y.1 = x
  · refine ⟨r n / l.1, div_pos (hr n) l.pos, (div_le_one l.pos).2 (by linarith [hr2 n, l.2]), fun z hz => ?_⟩
    have h1 : (𝒢).𝒟.chart (nodeOld x y) = chartInr (scl l zetaS) := attachChart_old_eq _ _ _ _ hy
    rw [h1, hx.nodal y hy]
    exact toY_attach_disk_zero D l hx hk r hr hr2 hc hr0 har ((parAt_of_eq x _ hy).trans h0) (mem_ball_zero_iff.1 hz)
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    have h1 : (𝒢).𝒟.chart (nodeOld x y) = chartInl (D.𝒟.chart y) := attachChart_old_ne _ _ _ _ hy
    rw [h1, Complex.ofReal_one, one_mul]
    refine toY_attach_disk_inl D l hx hk r hr hr2 hc hr0 har (attachDisk_old D l hx hk r hr hr2 hc hr0 har hy) (mem_ball_zero_iff.1 hz) (Or.inr ?_)
    exact (parAt_of_eq (X := (𝒢).X) _ _ (y := nodeOld x y) (nodeOld_of_ne hy)).trans ((at_old_eq_zero D l hx hk r hr hr2 hc hr0 har n y).2 h0)

theorem toY_old {n : ℕ} {y : nodalPts D.X} (h0 : (D.c n).at' y = 0) : (𝒢).toY n (nodeOld x y).1 = D.toY n y.1 := by
  obtain ⟨s, -, -, h⟩ := exists_old_disc D l hx hk r hr hr2 hc hr0 har h0
  have h1 := h 0 (mem_ball_self one_pos)
  rw [mul_zero, (attachDisk_nodal (𝒟 := D.𝒟) y).symm_zero] at h1
  exact (congrArg ((𝒢).toY n) (attachDisk_nodal (𝒟 := (𝒢).𝒟) (nodeOld x y)).symm_zero).symm.trans h1

theorem old_scale {n : ℕ} {y : nodalPts D.X} (h0 : (D.c n).at' y = 0) {φ : OpenPartialHomeomorph (Y n).S ℂ} (hφ : HolChart (Y n).j φ) (ht : ball 0 1 ⊆ φ.target) (h : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z = (𝒢).toY n (((𝒢).𝒟.chart (nodeOld x y)).symm z)) :
    ∃ s : ℝ, 0 < s ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (D.toY n y.1) ∧ ∀ᶠ q in 𝓝 (D.toY n y.1), nodeChartY D n y q = (s : ℂ) * φ q := by
  obtain ⟨s, hs, hs1, h1⟩ := exists_old_disc D l hx hk r hr hr2 hc hr0 har h0
  have h2 : φ.symm 0 = D.toY n y.1 := by
    rw [h 0 (mem_ball_self one_pos), h1 0 (mem_ball_self one_pos), mul_zero, (attachDisk_nodal (𝒟 := D.𝒟) y).symm_zero]
  have hb : ∀ z ∈ ball (0 : ℂ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]
  obtain ⟨h3, h4⟩ := eventually_scale (X := NodedSurface.ofNodal (Y n)) (φ := φ) (φ₀ := nodeChartY D n y) hs hs1 ht (fun z hz => (nodeChartY_symm h0 hz).1) h2 fun z hz => by
    exact ((h z hz).trans (h1 z hz)).trans ((nodeChartY_symm h0 (hb z hz)).2).symm
  have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ (D.toY n y.1) := hφ.smooth _ h3
  exact ⟨s, hs, h5.mdifferentiableAt (by simp), h4⟩

/-! ## 2. The nodal points -/

variable {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {τ : ℕ → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {rate : EndKind H → ℝ} {P : orbits H} {b : Bool} {S C : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {cx mx : ℝ} {qx : Q}

variable (P b x) in
/-- The constants at the nodal points of the surface with an attached sphere. -/
def attachC (l : SphereScale) (cx : ℝ) (c₀ : nodalPts D.X → ℝ) : nodalPts (GWMemoir.General.attach D.X x) → ℝ := open Classical in
  attachFn x cx (cx + EndKind.slope (some (P, b)) * neckLen 2) fun y => if y.1 = x then cx + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹) else c₀ y

theorem norm_dir {z : ℂ} {s : ℝ} (hs : 0 < s) : (s : ℂ) * z / (‖(s : ℂ) * z‖ : ℂ) = z / (‖z‖ : ℂ) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Complex.ofReal_mul, mul_div_mul_left _ _ hsc]

/-- **The forms at the nodal points after the insertion of a sphere.** -/
theorem NodeForms.attach {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} (hN : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hrate : ∀ κ, 0 < rate κ) (hflip : ∀ κ, rate (EndKind.flip κ) = rate κ)
    (hX : SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C (rate (some (P, b))) c m q cx mx qx) (hX' : ∀ y : nodalPts D.X, y.1 = x → κ y = some (P, b) ∧ c₀ y = cx ∧ m₀ y = mx ∧ q₀ y = qx)
    (hτ : ∀ n, τ n = σ n x + EndKind.slope (some (P, b)) * neckLen (r n)) :
    NodeForms (𝒢) B Φ (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ (cylA (some (P, b)) cx) : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ (cylU P b mx) : D.X.S ⊕ S2 → Q) rate
      (attachFn x (some (P, b)) (EndKind.flip (some (P, b))) κ) (attachC D x P b l cx c₀) (attachFn x mx mx m₀) (attachFn x 0 0 ϑ₀) (attachFn x qx qx q₀) := by
  have hrc : ∀ n, (r n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hr n).ne'
  have h2r : ∀ n, (2 * r n : ℂ) ≠ 0 := fun n => mul_ne_zero two_ne_zero (hrc n)
  have hnr : ∀ n, ‖(2 * r n : ℂ)‖ = 2 * r n := fun n => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]; norm_num
  have hbase : ∀ n, ((𝒢).c n).at' (nodeBase D.X x) = 2 * r n := fun n => attachPar_base (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n)
  have hinf : ∀ n, ((𝒢).c n).at' (nodeInfty D.X x) = 2 * r n := fun n => attachPar_infty (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n)
  have hz := at_old_eq_zero D l hx hk r hr hr2 hc hr0 har
  have hz0 : ∀ y, (∀ n, ((𝒢).c n).at' (nodeOld x y) = 0) → ∀ n, (D.c n).at' y = 0 := fun y h n => (hz n y).1 (h n)
  have hz1 : ∀ y, (∀ n, ((𝒢).c n).at' (nodeOld x y) ≠ 0) → ∀ n, (D.c n).at' y ≠ 0 := fun y h n h1 => h n ((hz n y).2 h1)
  have hne : ∀ y : nodalPts D.X, y.1 = x → (partner y).1 ≠ x := fun y h h1 => partner_ne y (Subtype.ext (h1.trans h.symm))
  have hold : ∀ y : nodalPts D.X, y.1 = x ∨ (partner y).1 = x → ∀ n, ((𝒢).c n).at' (nodeOld x y) = l.1 * (D.c n).at' y / r n := fun y h n => attachPar_old_of (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n) y h
  have hold' : ∀ y : nodalPts D.X, ¬(y.1 = x ∨ (partner y).1 = x) → ∀ n, ((𝒢).c n).at' (nodeOld x y) = (D.c n).at' y := fun y h n => attachPar_old_of_not (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n) y h
  have hl0 : (l.1 : ℂ) ≠ 0 := l.ne_zero
  have hsc : ∀ y : nodalPts D.X, (y.1 = x ∨ (partner y).1 = x) → (∀ n, (D.c n).at' y ≠ 0) → ∀ n, neckLen (((𝒢).c n).at' (nodeOld x y)) = neckLen ((D.c n).at' y) - neckLen (r n) - neckLen ((l.1 : ℂ)⁻¹) := fun y h h1 n => by
    rw [hold y h, div_eq_mul_inv, neckLen_mul (mul_ne_zero hl0 (h1 n)) (inv_ne_zero (hrc n)), neckLen_mul hl0 (h1 n), neckLen_inv, neckLen_inv]; ring
  have hσ1 : ∀ n (y : nodalPts D.X), y.1 ≠ x → (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ) (nodeOld x y).1 = σ n y.1 := fun n y h => by rw [nodeOld_of_ne h]; rfl
  have hσ0 : ∀ n (y : nodalPts D.X), y.1 = x → (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ) (nodeOld x y).1 = τ n := fun n y h => by rw [nodeOld_of_eq h]; rfl
  have hC1 : ∀ y : nodalPts D.X, y.1 ≠ x → attachC D x P b l cx c₀ (nodeOld x y) = c₀ y := fun y h => (attachFn_old _ _ _ y).trans (if_neg h)
  have hC0 : ∀ y : nodalPts D.X, y.1 = x → attachC D x P b l cx c₀ (nodeOld x y) = cx + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹) := fun y h => (attachFn_old _ _ _ y).trans (if_pos h)
  have hCb : attachC D x P b l cx c₀ (nodeBase D.X x) = cx := attachFn_base _ _ _
  have hCi : attachC D x P b l cx c₀ (nodeInfty D.X x) = cx + EndKind.slope (some (P, b)) * neckLen 2 := attachFn_infty _ _ _
  have pB : partner (X := (𝒢).X) (nodeBase D.X x) = nodeInfty D.X x := partner_nodeBase x
  have pI : partner (X := (𝒢).X) (nodeInfty D.X x) = nodeBase D.X x := partner_nodeInfty x
  have pO : ∀ y, partner (X := (𝒢).X) (nodeOld x y) = nodeOld x (partner y) := partner_nodeOld x
  exact {
    par := fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · exact Or.inr fun n => by rw [hbase]; exact h2r n
      · exact Or.inr fun n => by rw [hinf]; exact h2r n
      · exact (hN.par y).imp (fun h n => (hz n y).2 (h n)) fun h n h1 => h n ((hz n y).1 h1)
    form := fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · have hp : ∀ n, parAt (X := (𝒢).X) (Sum.inl x : D.X.S ⊕ S2) ((𝒢).c n) = 2 * r n := fun n => parAt_base (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n)
        have h1 := SpecialForm.attach_old (τ := τ) (a₁ := cylA (some (P, b)) cx) (u₁ := cylU P b mx) D l hx hk r hr hr2 hc hr0 har (attachDisk_base hx) hX (hrate _).le (fun n _ => by
          rw [hp, hnr]; exact ⟨h2r n, by nlinarith [hc n, l.2, norm_nonneg (parAt x (D.c n)), hr n]⟩) (by simp only [hp, hnr]; simpa using hr0.const_mul 2)
        exact ⟨_, _, _, _, _, h1.cast rfl (attachChart_base D.𝒟 x ψ l) (attachFn_base _ _ _) (congrArg rate (attachFn_base _ _ _)) hCb (attachFn_base _ _ _) (attachFn_base _ _ _)⟩
      · have h1 := SpecialForm.attach_infty D l hx hk r hr hr2 hc hr0 har hX (hrate _).le hτ
        exact ⟨_, _, _, _, _, h1.cast rfl (attachChart_infty D.𝒟 x ψ l) (attachFn_infty _ _ _) ((congrArg rate (attachFn_infty _ _ _)).trans (hflip _)) hCi (attachFn_infty _ _ _) (attachFn_infty _ _ _)⟩
      · by_cases hy : y.1 = x
        · obtain ⟨e1, e2, e3, e4⟩ := hX' y hy
          have h1 := SpecialForm.attach_zero D l hx hk r hr hr2 hc hr0 har hX (hrate _).le hτ
          exact ⟨_, _, _, _, _, h1.cast (nodeOld_of_eq hy) (attachChart_old_eq D.𝒟 x ψ l hy) ((attachFn_old _ _ _ y).trans e1) (congrArg rate ((attachFn_old _ _ _ y).trans e1)) (hC0 y hy) ((attachFn_old _ _ _ y).trans e3) ((attachFn_old _ _ _ y).trans e4)⟩
        · obtain ⟨S', C', c', m', q', h2⟩ := hN.form y
          have hp : ∀ n, parAt (X := (𝒢).X) (Sum.inl y.1 : D.X.S ⊕ S2) ((𝒢).c n) = ((𝒢).c n).at' (nodeOld x y) := fun n => parAt_of_eq (X := (𝒢).X) _ _ (nodeOld_of_ne hy)
          have h1 := SpecialForm.attach_old (τ := τ) (a₁ := cylA (some (P, b)) cx) (u₁ := cylU P b mx) D l hx hk r hr hr2 hc hr0 har (attachDisk_old D l hx hk r hr hr2 hc hr0 har hy) h2 (hrate _).le (fun n h3 => by
            rw [hp]; rw [parAt_of_eq y.1 _ rfl] at h3 ⊢
            exact ⟨fun h4 => h3 ((hz n y).1 h4), norm_at_old_le D l hx hk r hr hr2 hc hr0 har n y⟩) (by simp only [hp]; exact tendsto_zero_iff_norm_tendsto_zero.1 ((𝒢).c_lim (nodeOld x y)))
          exact ⟨_, _, _, _, _, h1.cast (nodeOld_of_ne hy) (attachChart_old_ne D.𝒟 x ψ l hy) (attachFn_old _ _ _ y) (congrArg rate (attachFn_old _ _ _ y)) (hC1 y hy) (attachFn_old _ _ _ y) (attachFn_old _ _ _ y)⟩
    kind := fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [pB, attachFn_infty, attachFn_base]
      · rw [pI, attachFn_infty, attachFn_base]; cases b <;> rfl
      · rw [pO, attachFn_old, attachFn_old, hN.kind]
    angle_eq := fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [pB, attachFn_infty, attachFn_base]
      · rw [pI, attachFn_infty, attachFn_base]
      · rw [pO, attachFn_old, attachFn_old, hN.angle_eq]
    angle := fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · simp only [pB, attachFn_infty, attachFn_base, mul_zero, add_zero]
      · simp only [pI, attachFn_infty, attachFn_base, mul_zero, add_zero]
      · simp only [pO, attachFn_old]; exact hN.angle y
    point := fun ξ => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [pB, attachFn_infty, attachFn_base]
      · rw [pI, attachFn_infty, attachFn_base]
      · rw [pO, attachFn_old, attachFn_old, hN.point]
    shift := fun ξ h => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [pB, hCb, hCi, attachFn_base]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hbase, neckLen_mul two_ne_zero (hrc n)]
        change _ = τ n - σ n x - _
        rw [hτ]; ring
      · rw [pI, hCb, hCi, attachFn_infty, EndKind.slope_flip]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hinf, neckLen_mul two_ne_zero (hrc n)]
        change _ = σ n x - τ n - _
        rw [hτ]; ring
      · rw [attachFn_old] at h ⊢
        rw [pO]
        by_cases hy : y.1 = x
        · obtain ⟨e1, e2, -, -⟩ := hX' y hy
          have h1 := hz1 y (h.resolve_right (by rw [e1]; simp))
          have h2 := (hN.shift y (Or.inl h1)).add_const (EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹))
          rw [hC0 y hy, hC1 _ (hne y hy), ← e2]
          rw [sub_add_eq_add_sub] at h2
          refine h2.congr fun n => ?_
          rw [hσ1 n _ (hne y hy), hσ0 n y hy, hsc y (Or.inl hy) h1, e1, hτ, ← hy]; ring
        · by_cases hy' : (partner y).1 = x
          · obtain ⟨e1, e2, -, -⟩ := hX' _ hy'
            have e3 : (κ y).slope = -EndKind.slope (some (P, b)) := by rw [← e1, hN.kind, EndKind.slope_flip, neg_neg]
            have h1 := hz1 y (h.resolve_right fun h1 => by
              have h2 := hN.kind y; rw [e1, h1] at h2; cases h2)
            have h2 := (hN.shift y (Or.inl h1)).sub_const (EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹))
            rw [hC1 y hy, hC0 _ hy', ← e2, ← sub_sub]
            refine h2.congr fun n => ?_
            rw [hσ1 n y hy, hσ0 n _ hy', hsc y (Or.inr hy') h1, e3, hτ, hy']; ring
          · rw [hC1 y hy, hC1 _ hy']
            refine (hN.shift y (h.imp_left (hz1 y))).congr fun n => ?_
            rw [hσ1 n y hy, hσ1 n _ hy', hold' y (not_or.2 ⟨hy, hy'⟩)]
    dir := fun ξ h => by
      have h0 : expPolar (0, 0) = 1 := by simp [expPolar]
      have h1 : ∀ n, (2 * r n : ℂ) / (‖(2 * r n : ℂ)‖ : ℂ) = 1 := fun n => by
        rw [hnr]; push_cast; exact div_self (h2r n)
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · rw [attachFn_base, h0]
        exact tendsto_const_nhds.congr fun n => by rw [hbase, h1]
      · rw [attachFn_infty, h0]
        exact tendsto_const_nhds.congr fun n => by rw [hinf, h1]
      · rw [attachFn_old]
        refine (hN.dir y (hz1 y h)).congr fun n => ?_
        by_cases hy : y.1 = x ∨ (partner y).1 = x
        · have h2 : (l.1 : ℂ) * (D.c n).at' y / r n = ((l.1 / r n : ℝ) : ℂ) * (D.c n).at' y := by push_cast; ring
          rw [hold y hy, h2, norm_dir (div_pos l.pos (hr n))]
        · rw [hold' y hy]
    node := fun ξ h h1 => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · exact absurd ((hbase 0).symm.trans (h 0)) (h2r 0)
      · exact absurd ((hinf 0).symm.trans (h 0)) (h2r 0)
      · rw [attachFn_old] at h1
        filter_upwards [hN.node y (hz0 y h) h1] with n hn
        rw [toY_old D l hx hk r hr hr2 hc hr0 har (hz0 y h n)]; exact hn
    iface := fun ξ h P' b' h1 => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · exact absurd ((hbase 0).symm.trans (h 0)) (h2r 0)
      · exact absurd ((hinf 0).symm.trans (h 0)) (h2r 0)
      · rw [attachFn_old] at h1
        have h2 := hz0 y h
        filter_upwards [hN.iface y h2 P' b' h1] with n hn
        rw [pO, toY_old D l hx hk r hr hr2 hc hr0 har (h2 n), toY_old D l hx hk r hr hr2 hc hr0 har (y := partner y) (((D.c n).at_partner y).trans (h2 n))]; exact hn
    angleNum := fun ξ h P' h1 => by
      rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
      · exact absurd ((hbase 0).symm.trans (h 0)) (h2r 0)
      · exact absurd ((hinf 0).symm.trans (h 0)) (h2r 0)
      · rw [attachFn_old] at h1 ⊢
        have h2 := hz0 y h
        have h2' : ∀ n, (D.c n).at' (partner y) = 0 := fun n => ((D.c n).at_partner y).trans (h2 n)
        obtain ⟨ρ, h3, h4⟩ := hN.angleNum y h2 P' h1
        refine ⟨ρ, h3, ?_⟩
        filter_upwards [h4] with n hn φ φ' a1 a2 a3 a4 a5 a6
        rw [pO] at a6 ⊢
        rw [toY_old D l hx hk r hr hr2 hc hr0 har (h2 n), toY_old D l hx hk r hr hr2 hc hr0 har (h2' n)]
        obtain ⟨s, b1, b2, b3⟩ := old_scale D l hx hk r hr hr2 hc hr0 har (h2 n) a1 a3 a5
        obtain ⟨s', c1, c2, c3⟩ := old_scale D l hx hk r hr hr2 hc hr0 har (h2' n) a2 a4 a6
        refine angleNum_scale_left (X := NodedSurface.ofNodal (Y n)) b1 b2 b3 (angleNum_scale_right (X := NodedSurface.ofNodal (Y n)) c1 c2 c3 ?_)
        exact hn _ _ (holChart_nodeChartY (h2 n)) (holChart_nodeChartY (h2' n)) (fun z hz => (nodeChartY_symm (h2 n) hz).1) (fun z hz => (nodeChartY_symm (h2' n) hz).1) (fun z hz => (nodeChartY_symm (h2 n) hz).2) fun z hz => (nodeChartY_symm (h2' n) hz).2 }

end SFT.Compactness
