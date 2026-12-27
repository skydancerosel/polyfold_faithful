import SFT.Orientation.NeckFitDeck
import SFT.Building.IndexGlueNear
import SFT.Building.DropCylinderAngle
import SFT.Hamiltonian.RigidCount

/-!
# The markers at the interface of a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 1.9; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and §18.3.

At an interface pair with the orbit `P`, the phase `m`, the twist `ϑ` and the covering number `k`, the fitted frames use the coordinates of the chart, rotated by `-(m + j)/k` at the first point and by `(m + j)/k + ϑ` at the second one, `j ∈ ℤ`. Two rays which form the matching angle, and along which the map converges to the base
point of the orbit, are positive real in these coordinates for one common integer `j`, if the loop of the chart starts at the base point; for an arbitrary loop `γ` with the base point `γ(c)`, the integer `j` is replaced by the real number `j - c`.

* `exists_int_of_angle`: this statement at one pair.
* **`exists_int_of_fits`**: for a building `join M` and decorations of its two parts which fit to `M`: at each interface pair one integer, for the marker at the lower part and the marker at the upper part. At a pair with an end of a trivial cylinder only one of the two markers belongs to a decoration.
* **`exists_isMarked_of_fits`**: the integers, if the loops of the chart start at the base points.
* **`exists_shift_of_fits`**: the same with the real numbers `s = j - c`, for every chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Orientation

open EndSystem EndBundle BuildingDisks NodedSurface SFT.Filler ChartData BuildingData Building

/-! ## 1. Rays and rotated coordinates -/

section Rays

variable {X : NodedSurface} {x y : X.S} {φ ψ : OpenPartialHomeomorph X.S ℂ}

theorem dφ_rotChart (h : X.IsHolChart φ x) {v : E2} {r θ : ℝ} (e : X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) (ϑ : ℝ) :
    X.dφ (rotChart ϑ φ) x v = r * Complex.exp (-2 * Real.pi * ((θ - ϑ : ℝ) : ℂ) * Complex.I) := by
  refine ((h.mulChart _).2 v).trans ?_
  rw [e, Units.val_mk0, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The rotation by the angle of a ray makes it positive real. -/
theorem dφ_rotChart_self (h : X.IsHolChart φ x) {v : E2} {r θ : ℝ} (e : X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) : X.dφ (rotChart θ φ) x v = r := by
  rw [dφ_rotChart h e, sub_self]; simp

theorem _root_.SFT.NodedSurface.IsAngle.exists_right {A : Set (E2 × E2)} (hA : X.IsAngle x y A) {v : E2} (hv : v ≠ 0) : ∃ w, (v, w) ∈ A := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
  obtain ⟨c, -, rfl⟩ := (isAngle_iff_chart hφ hψ).1 hA
  have h0 : X.dφ φ x v ≠ 0 := fun h => hv (hφ.dφ_injective (h.trans (map_zero _).symm))
  obtain ⟨w, hw⟩ := hψ.dφ_surjective (c / X.dφ φ x v)
  refine ⟨w, 1, one_pos, ?_⟩
  change X.dφ φ x v * X.dφ ψ y w = _
  rw [hw, mul_div_cancel₀ _ h0, Complex.ofReal_one, one_mul]

theorem _root_.SFT.NodedSurface.IsAngle.exists_left {A : Set (E2 × E2)} (hA : X.IsAngle x y A) {w : E2} (hw : w ≠ 0) : ∃ v, (v, w) ∈ A := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
  obtain ⟨c, -, rfl⟩ := (isAngle_iff_chart hφ hψ).1 hA
  have h0 : X.dφ ψ y w ≠ 0 := fun h => hw (hψ.dφ_injective (h.trans (map_zero _).symm))
  obtain ⟨v, hv⟩ := hφ.dφ_surjective (c / X.dφ ψ y w)
  refine ⟨v, 1, one_pos, ?_⟩
  change X.dφ φ x v * X.dφ ψ y w = _
  rw [hv, div_mul_cancel₀ _ h0, Complex.ofReal_one, one_mul]

theorem _root_.SFT.NodedSurface.IsAngle.ne_zero {A : Set (E2 × E2)} (hA : X.IsAngle x y A) {v w : E2} (h : (v, w) ∈ A) : v ≠ 0 := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
  obtain ⟨c, hc, rfl⟩ := (isAngle_iff_chart hφ hψ).1 hA
  obtain ⟨r, hr, e⟩ := h
  rintro rfl
  change X.dφ φ x 0 * _ = _ at e
  rw [map_zero, zero_mul] at e
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hc e.symm

end Rays

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}

/-! ## 2. One interface pair -/

/-- The end of the map at a puncture, as a representation of the class of the first weight. -/
theorem _root_.SFT.OrbitData.endRep {Y : NodedSurface} {W : EndSystem Y} {a : Y.S → ℝ} {u : Y.S → Q} (𝒪 : OrbitData W J a u) (x : W.Γ) : Y.EndRep 3 (W.w 0 x.1) (𝒪.ε x) (𝒪.P x) a u (𝒪.φ x) (𝒪.c x) (𝒪.γ x) :=
  ⟨(𝒪.end_ x).end_.a_cls 3 0, fun f hf => (𝒪.end_ x).end_.u_cls f hf 3 0⟩

/-- **The integer `j` at an interface pair.** Let `(r₁, r₂)` be a pair of rays in the matching angle such that the map converges to `γ(c)` along `r₁`, `γ` the loop of the chart. Then, for one integer `j`, the ray `r₁` is positive real in the coordinate rotated by `-(m + j - c)/k`, and `r₂` in the coordinate rotated by
`(m + j - c)/k + ϑ`. -/
theorem exists_int_of_angle (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) (c : ℝ) {r₁ r₂ : E2} (h0 : r₁ ≠ 0)
    (hl : (NodedSurface.sigma X.Y).IsDirLimit X.B.u z.1.1 r₁ (X.L.γ z.1.1 (c : S¹))) (ha : (r₁, r₂) ∈ X.B.angle z.1.1 z.1.2) :
    ∃ j : ℤ, (∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + j - c) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 r₁ = r) ∧
      ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + j - c) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 r₂ = r := by
  obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
  obtain ⟨ψ, hψ⟩ := lemma_18_13_std (J := J) P.2 γ hγ
  obtain ⟨𝒪, ⟨e1, e2, e3, e4⟩, -⟩ := exists_orbitData_fit_deck 0 hB z hP hγ' hψ
  have hk : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
  have h1 := 𝒪.endRep ⟨z.1.1, (iface_punct z).1⟩
  have hw := (endSystem δ X.hB).lt 0 z.1.1
  have hγe : (𝒪.γ ⟨z.1.1, (iface_punct z).1⟩).1 = γ.1 := by rw [← 𝒪.hψ, e4, hψ]
  have hχ : (NodedSurface.sigma X.Y).IsHolChart (X.𝓕.𝔅.chart z.1.1) z.1.1 := chart_hol _
  obtain ⟨ρ, hρ, θ, hθ⟩ := hχ.exists_dir h0
  have h2 := dφ_rotChart hχ hθ (-((((ZSp.par X.v₀).1 z).2.2.1 + (0 : ℤ)) / P.1.k))
  have h3 := (h1.isDirLimit_iff (q := X.L.γ z.1.1 (c : S¹)) (Or.inl e2) le_rfl hw (e1 ▸ isHolChart_rotChart hχ _) hρ (e1 ▸ h2)).1 hl
  rw [hγe, e2, e3, hγ'] at h3
  have h4 := γ.2.inj h3
  obtain ⟨N, hN⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (show ((c - 1 * P.1.k * (θ - -((((ZSp.par X.v₀).1 z).2.2.1 + (0 : ℤ)) / P.1.k)) : ℝ) : S¹) = 0 by rw [AddCircle.coe_sub, h4, sub_self])
  rw [zsmul_eq_mul, mul_one] at hN
  have h5 : -((((ZSp.par X.v₀).1 z).2.2.1 + N - c) / P.1.k) = θ := by
    rw [hN]; field_simp; push_cast; ring
  refine ⟨N, ⟨ρ, hρ, h5 ▸ dφ_rotChart_self hχ hθ⟩, ?_⟩
  have ha' : (r₁, r₂) ∈ angleOf δ X.𝓕.𝔅 X.hB X.v₀ z.1.1 z.1.2 := by rw [X.h₀.2]; exact ha
  obtain ⟨hi, R, hR, e⟩ := (mem_angleOf _).1 ha'
  change (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1.1) z.1.1 r₁ * (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1.2) z.1.2 r₂ = R * Complex.exp (-2 * Real.pi * ((ZSp.par X.v₀).1 z).2.2.2 * Complex.I) at e
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h6 : (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1.2) z.1.2 r₂ = (R / ρ : ℝ) * Complex.exp (-2 * Real.pi * ((((ZSp.par X.v₀).1 z).2.2.2 - θ : ℝ) : ℂ) * Complex.I) := by
    refine mul_left_cancel₀ (mul_ne_zero hρ' (Complex.exp_ne_zero (-2 * Real.pi * θ * Complex.I))) ?_
    rw [← hθ, e, hθ, Complex.ofReal_div]
    have h7 : Complex.exp (-2 * Real.pi * ((ZSp.par X.v₀).1 z).2.2.2 * Complex.I) = Complex.exp (-2 * Real.pi * θ * Complex.I) * Complex.exp (-2 * Real.pi * ((((ZSp.par X.v₀).1 z).2.2.2 - θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h7]; field_simp
  have h8 : (((ZSp.par X.v₀).1 z).2.2.1 + N - c) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2 = ((ZSp.par X.v₀).1 z).2.2.2 - θ := by rw [← h5]; ring
  exact ⟨R / ρ, div_pos hR hρ, h8 ▸ dφ_rotChart_self (chart_hol _) h6⟩

/-- The limits along the rays at the second point of an interface pair are unique. -/
theorem dirLimit_unique_right (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {w : E2} (hw : w ≠ 0) {q q' : Q} (h : (NodedSurface.sigma X.Y).IsDirLimit X.B.u z.1.2 w q) (h' : (NodedSurface.sigma X.Y).IsDirLimit X.B.u z.1.2 w q') : q = q' := by
  obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
  obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
  obtain ⟨ψ, hψ⟩ := lemma_18_13_std (J := J) P.2 γ hγ
  obtain ⟨𝒪, -, -⟩ := exists_orbitData_fit_deck 0 hB z hP hγ' hψ
  let x : (endSystem δ X.hB).Γ := ⟨z.1.2, (iface_punct z).2⟩
  obtain ⟨ρ, hρ, θ, hθ⟩ := (𝒪.end_ x).end_.hol.exists_dir hw
  have h1 := fun q => (𝒪.endRep x).isDirLimit_iff (q := q) (𝒪.end_ x).sign le_rfl ((endSystem δ X.hB).lt 0 x.1) (𝒪.end_ x).end_.hol hρ hθ
  exact ((h1 q).1 h).trans ((h1 q').1 h').symm

/-! ## 3. The joined building -/

section Join

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-- The point `x` of the lower part `v` in the building `join M`. -/
def joinLow (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (x : v.dom.S) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low (old M.lowP le_rfl (δ.δ 0).pos hv x)

/-- The point `y` of the upper part `u` in the building `join M`. -/
def joinUpp (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (y : u.dom.S) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp (old M.uppP le_rfl (δ.δ 0).pos hu y)

theorem isDirLimit_joinLow {x : v.dom.S} {w : E2} {q : Q} (h : v.dom.IsDirLimit v.data.u x w q) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (joinLow hv hu M x) w q := by
  have h1 := (agree_old M.lowP le_rfl (δ.δ 0).pos hv).isDirLimit_iff.1 h
  rw [tm_old] at h1
  have h2 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_low.isDirLimit_iff.1 h1
  rw [Matching.tm_low] at h2
  exact h2

theorem isDirLimit_joinUpp {y : u.dom.S} {w : E2} {q : Q} (h : u.dom.IsDirLimit u.data.u y w q) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (joinUpp hv hu M y) w q := by
  have h1 := (agree_old M.uppP le_rfl (δ.δ 0).pos hu).isDirLimit_iff.1 h
  rw [tm_old] at h1
  have h2 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_upp.isDirLimit_iff.1 h1
  rw [Matching.tm_upp] at h2
  exact h2

/-- **The interface pairs of `join M`** are the pairs of the completed matching. -/
theorem exists_core_pair {s t : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} (h : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface s t) :
    ∃ w, s = (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low w.1 ∧ t = (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e w).1 := by
  rcases (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cases s with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cases t with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ((isFlat_plus (P := M.lowP) (hk := le_rfl) (hδ := (δ.δ 0).pos) (hv := hv)).not_isIface _ _ (((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isIface_low _ _).1 h)).elim
  · obtain ⟨w, rfl, rfl⟩ := ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isIface_cross _ _).1 h
    exact ⟨w, rfl, rfl⟩
  · exact ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).not_isIface _ _ h).elim
  · exact ((isFlat_plus (P := M.uppP) (hk := le_rfl) (hδ := (δ.δ 0).pos) (hv := hu)).not_isIface _ _ (((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isIface_upp _ _).1 h)).elim

variable {bp : orbits H → Q}

/-- **The integers `j` for a joined building.** Let the building at the centre of a chart be isomorphic to `join M`, and let `d`, `d'` be decorations of the lower and of the upper part which fit to `M`. Let the base point of the orbit at the pair `z` be `γ(c_z)`, `γ` the loop of the chart. Then there is an integer `j_z` for each
interface pair `z` such that the marker of `d` at the first point of `z`, if this is an end of `v`, is positive real in the coordinate rotated by `-(m + j_z - c_z)/k`, and the marker of `d'` at the second point, if this is an end of `u`, in the coordinate rotated by `(m + j_z - c_z)/k + ϑ`. All partial matchings `M` are allowed. -/
theorem exists_int_of_fits (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') (c : IfacePair X.B → ℝ)
    (hc : ∀ z P, X.B.orbit z.1.1 = some P → X.L.γ z.1.1 (c z : S¹) = bp P) :
    ∃ jj : IfacePair X.B → ℤ, ∀ z P, X.B.orbit z.1.1 = some P →
      (∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + jj z - c z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 (f.φ.D (joinLow hv hu M x) (d.ray x)) = r) ∧
      ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + jj z - c z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 (f.φ.D (joinUpp hv hu M y) (d'.ray y)) = r := by
  suffices key : ∀ z, ∃ j : ℤ, ∀ P, X.B.orbit z.1.1 = some P →
      (∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + j - c z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 (f.φ.D (joinLow hv hu M x) (d.ray x)) = r) ∧
      ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + j - c z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 (f.φ.D (joinUpp hv hu M y) (d'.ray y)) = r by
    choose jj h using key
    exact ⟨jj, h⟩
  intro z
  obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
  have hP2 : X.B.orbit z.1.2 = some P := (X.hB.orbit_iface _ _ z.2).symm.trans hP
  suffices h : ∃ j : ℤ, (∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + j - c z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 (f.φ.D (joinLow hv hu M x) (d.ray x)) = r) ∧
      ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + j - c z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 (f.φ.D (joinUpp hv hu M y) (d'.ray y)) = r by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, fun P' hP' => by obtain rfl := Option.some.inj (hP.symm.trans hP'); exact hj⟩
  have hN := isCore_coreOf (k := 3) le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  obtain ⟨s, hs⟩ : ∃ s, f.φ.φ s = z.1.1 := f.φ.φ.surjective _
  obtain ⟨t, ht⟩ : ∃ t, f.φ.φ t = z.1.2 := f.φ.φ.surjective _
  have hst : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface s t := by
    refine (f.iface_iff s t).1 ?_
    rw [hs, ht]; exact z.2
  obtain ⟨w, rfl, rfl⟩ := exists_core_pair hst
  -- the points of `v` and `u` at the pair, and the limits along the markers
  have ix : ∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → old M.lowP le_rfl (δ.δ 0).pos hv x = w.1 := fun x hx => (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isEmb_low.injective (f.φ.φ.injective (hx.trans hs.symm))
  have iy : ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → old M.uppP le_rfl (δ.δ 0).pos hu y = ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e w).1 := fun y hy => (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isEmb_upp.injective (f.φ.φ.injective (hy.trans ht.symm))
  have px : ∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → x ∈ v.data.pos := fun x hx => by
    have h1 := w.2
    rw [← ix x hx] at h1
    exact h1
  have py : ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → y ∈ u.data.neg := fun y hy => by
    have h1 := ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e w).2
    rw [← iy y hy] at h1
    exact h1
  have lx : ∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → (NodedSurface.sigma X.Y).IsDirLimit X.B.u z.1.1 (f.φ.D (joinLow hv hu M x) (d.ray x)) (bp P) := fun x hx => by
    have h1 := (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt (joinLow hv hu M x)).symm
    have h2 := f.isDirLimit_iff.2 (isDirLimit_joinLow (hv := hv) (hu := hu) (M := M) (d.lim x (Or.inl (px x hx)) P (h1.trans ((congrArg X.B.orbit hx).trans hP))))
    rwa [hx] at h2
  have ly : ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → (NodedSurface.sigma X.Y).IsDirLimit X.B.u z.1.2 (f.φ.D (joinUpp hv hu M y) (d'.ray y)) (bp P) := fun y hy => by
    have h1 := (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt (joinUpp hv hu M y)).symm
    have h2 := f.isDirLimit_iff.2 (isDirLimit_joinUpp (hv := hv) (hu := hu) (M := M) (d'.lim y (Or.inr (py y hy)) P (h1.trans ((congrArg X.B.orbit hy).trans hP2))))
    rwa [hy] at h2
  have hA := X.hB.angle_iface _ _ z.2
  by_cases hx : ∃ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1
  · obtain ⟨x, hx⟩ := hx
    have ux : ∀ x', f.φ.φ (joinLow hv hu M x') = z.1.1 → x' = x := fun x' hx' => old_inj ((ix x' hx').trans (ix x hx).symm)
    have n1 : f.φ.D (joinLow hv hu M x) (d.ray x) ≠ 0 := D_ne_zero f.φ _ (d.ray_ne x)
    have l1 := lx x hx
    rw [← hc z P hP] at l1
    by_cases hy : ∃ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2
    · obtain ⟨y, hy⟩ := hy
      have uy : ∀ y', f.φ.φ (joinUpp hv hu M y') = z.1.2 → y' = y := fun y' hy' => old_inj ((iy y' hy').trans (iy y hy).symm)
      -- both ends belong to the matching
      have w1 : w = oldP ⟨x, px x hx⟩ := Subtype.ext (ix x hx).symm
      have w2 : (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e w = oldN ⟨y, py y hy⟩ := Subtype.ext (iy y hy).symm
      have hm : (⟨x, px x hx⟩ : v.data.pos) ∈ M.dom := (hN.mem_dom _).2 ⟨_, by rw [← w1]; exact w2⟩
      have hy' : M.e ⟨⟨x, px x hx⟩, hm⟩ = ⟨y, py y hy⟩ := oldN_inj ((hN.e_old ⟨_, hm⟩).symm.trans (by rw [← w1]; exact w2))
      have h1 := hd ⟨⟨x, px x hx⟩, hm⟩
      rw [hy', ← hN.angle, ← w1] at h1
      have h2 : (d.ray x, d'.ray y) ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.angle (joinLow hv hu M x) (joinUpp hv hu M y) := ⟨w, ix x hx, iy y hy, h1⟩
      have h3 : (f.φ.D (joinLow hv hu M x) (d.ray x), f.φ.D (joinUpp hv hu M y) (d'.ray y)) ∈ X.B.angle z.1.1 z.1.2 := by
        have h4 : (f.φ.D (joinLow hv hu M x) (d.ray x), f.φ.D (joinUpp hv hu M y) (d'.ray y)) ∈ (bld X.hB).data.angle (f.φ.φ (joinLow hv hu M x)) (f.φ.φ (joinUpp hv hu M y)) := by
          rw [f.angle]; exact ⟨_, h2, rfl⟩
        rwa [hx, hy] at h4
      obtain ⟨j, j1, j2⟩ := exists_int_of_angle hB z hP (c z) n1 l1 h3
      exact ⟨j, fun x' hx' => by obtain rfl := ux x' hx'; exact j1, fun y' hy' => by obtain rfl := uy y' hy'; exact j2⟩
    · obtain ⟨r₂, hr⟩ := hA.exists_right n1
      obtain ⟨j, j1, -⟩ := exists_int_of_angle hB z hP (c z) n1 l1 hr
      exact ⟨j, fun x' hx' => by obtain rfl := ux x' hx'; exact j1, fun y hy' => (hy ⟨y, hy'⟩).elim⟩
  · by_cases hy : ∃ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2
    · obtain ⟨y, hy⟩ := hy
      have uy : ∀ y', f.φ.φ (joinUpp hv hu M y') = z.1.2 → y' = y := fun y' hy' => old_inj ((iy y' hy').trans (iy y hy).symm)
      have n2 : f.φ.D (joinUpp hv hu M y) (d'.ray y) ≠ 0 := D_ne_zero f.φ _ (d'.ray_ne y)
      obtain ⟨r₁, hr⟩ := hA.exists_left n2
      obtain ⟨q, q1, q2⟩ := X.hB.angle_match _ _ _ hr
      obtain rfl := dirLimit_unique_right hB z n2 (ly y hy) q2
      rw [← hc z P hP] at q1
      obtain ⟨j, -, j2⟩ := exists_int_of_angle hB z hP (c z) (hA.ne_zero hr) q1 hr
      exact ⟨j, fun x hx' => (hx ⟨x, hx'⟩).elim, fun y' hy' => by obtain rfl := uy y' hy'; exact j2⟩
    · exact ⟨0, fun x hx' => (hx ⟨x, hx'⟩).elim, fun y hy' => (hy ⟨y, hy'⟩).elim⟩

/-- **The shifts for an arbitrary chart.** Let the building at the centre of a chart be isomorphic to `join M`, and let `d`, `d'` fit to `M`. Then there is a real number `s_z` for each interface pair `z` such that `γ(- s_z)` is the base point, `γ` the loop of the chart, and the marker of `d` at the first point of `z` is positive real in
the coordinate rotated by `-(m + s_z)/k`, and the marker of `d'` at the second point in the coordinate rotated by `(m + s_z)/k + ϑ`. -/
theorem exists_shift_of_fits (hbp : IsBase H bp) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') :
    ∃ s : IfacePair X.B → ℝ, ∀ z P, X.B.orbit z.1.1 = some P → X.L.γ z.1.1 ((-s z : ℝ) : S¹) = bp P ∧
      (∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + s z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 (f.φ.D (joinLow hv hu M x) (d.ray x)) = r) ∧
      ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + s z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 (f.φ.D (joinUpp hv hu M y) (d'.ray y)) = r := by
  have key : ∀ z : IfacePair X.B, ∃ c : ℝ, ∀ P, X.B.orbit z.1.1 = some P → X.L.γ z.1.1 (c : S¹) = bp P := fun z => by
    obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
    obtain ⟨γ₁, h₁, t, ht⟩ := hbp P
    obtain ⟨θ, hθ⟩ := (P.1.mem_reps_iff hγ).1 h₁
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (t + θ)
    refine ⟨c, fun P' hP' => ?_⟩
    obtain rfl := Option.some.inj (hP.symm.trans hP')
    rw [hγ', ← ht, hθ]
    exact congrArg γ.1 hc
  choose c hc using key
  obtain ⟨jj, h⟩ := exists_int_of_fits hB f hd c hc
  refine ⟨fun z => jj z - c z, fun z P hP => ⟨?_, ?_⟩⟩
  · rw [← hc z P hP, neg_sub, sub_eq_add_neg, ← Int.cast_neg, coe_add_int]
  · have h1 := h z P hP
    simp only [add_sub_assoc] at h1
    exact h1

/-- **The integers, if the loops of the chart start at the base points.** There is a function `jj` such that for all pairs of rotations `ϑ` with the values `(-(m + jj z)/k, (m + jj z)/k + ϑ_z)` at the interface pairs `z`, the markers of `d` and `d'` at the interface are positive real in the coordinates rotated by `ϑ`. -/
theorem exists_isMarked_of_fits (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d')
    (hc : ∀ z P, X.B.orbit z = some P → X.L.γ z 0 = bp P) :
    ∃ jj : IfacePair X.B → ℤ, ∀ ϑ : Pr X.B → ℝ × ℝ, (∀ z, ∀ P : orbits H, X.B.orbit z.1.1 = some P → ϑ (.inl z) = (-((((ZSp.par X.v₀).1 z).2.2.1 + jj z) / P.1.k), (((ZSp.par X.v₀).1 z).2.2.1 + jj z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2)) → ∀ z : IfacePair X.B,
      (∀ x : v.dom.S, f.φ.φ (joinLow hv hu M x) = z.1.1 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (ϑ (.inl z)).1 (X.𝓕.𝔅.chart z.1.1)) z.1.1 (f.φ.D (joinLow hv hu M x) (d.ray x)) = r) ∧
      ∀ y : u.dom.S, f.φ.φ (joinUpp hv hu M y) = z.1.2 → ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (ϑ (.inl z)).2 (X.𝓕.𝔅.chart z.1.2)) z.1.2 (f.φ.D (joinUpp hv hu M y) (d'.ray y)) = r := by
  obtain ⟨jj, h⟩ := exists_int_of_fits hB f hd (fun _ => 0) fun z P hP => by rw [AddCircle.coe_zero]; exact hc _ P hP
  refine ⟨jj, fun ϑ hϑ z => ?_⟩
  obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
  have h1 := h z P hP
  simp only [sub_zero] at h1
  rw [hϑ z P hP]
  exact h1

end Join

end SFT.Orientation
