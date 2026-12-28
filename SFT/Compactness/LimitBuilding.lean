import SFT.Compactness.LimitEnds
import SFT.Building.OrderedCompactness
import SFT.Building.PubBuildingIff
import SFT.Building.PubCompactness
import GWMemoir.General.GenusInvariance
import GWMemoir.General.BubbleTreeState

/-!
# The building which is made from the floors of a limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1, 7.2 and 10.2.3, 10.2.4.  At the end of the proof in 10.2.4 the components of the limit have levels, the maps converge at the nodal points or have the
same periodic orbit on both sides, and the text concludes that this is a stable holomorphic building.  Here is this conclusion for the definitions which we use.

* `FloorData`: the data: a noded surface with points `p_i`, each of which is a marked point, a positive or a negative puncture; maps, floors, orbits, and at each nodal pair coordinates and the matching `θ ↔ r θ⁻¹` of the circles of directions.
* `FloorData.IsIfaceAt`, **`FloorData.IsLimit`**: the properties: at a nodal pair either the floors are equal and the map is holomorphic at both points with equal values, or the floors differ by one, the two ends have one orbit, and the limits in the directions match.
* `FloorData.building`, **`FloorData.IsLimit.isCurveBuilding`**: the building, and the conditions of 7.1 and 7.2 except stability.
* `FloorData.angleNum`: the angle at a pair has the number `r`, as in the definition of convergence.
* `FloorData.ordered`, **`FloorData.IsLimit.hasSignature`**: the building with its lists of points, and its signature.
* **`FloorData.isIfaceAt_of_decaysOn`**: the conditions at a pair between two floors, from the form of the ends in 10.2.3.
* `genera_of_gluedSeq`: the genus of the limit surface.

The file `LimitBuildingExample` shows that each holomorphic building is obtained in this way.

The text does not mention free punctures of a component below the top level or above the lowest level; since in 7.2 all positive punctures of a level are matched with the negative punctures of the next one, trivial cylinders are inserted at these punctures too.  Here this is a condition on the data.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The data -/

variable (H) in
/-- **A noded surface with maps, floors and orbits.**  The points `p_i` are marked points if `kind i = none`, positive punctures if `kind i = some true` and negative punctures if `kind i = some false`. -/
structure FloorData (X : NodedSurface) (M : ℕ) where
  pt : Fin M ↪ X.S
  kind : Fin M → Option Bool
  /-- height minus one -/
  top : ℕ
  floor : X.S → ℕ
  a : X.S → ℝ
  u : X.S → Q
  /-- the periodic orbits; only the values at the punctures are used -/
  orbit : X.S → OrbitsStar H
  /-- coordinates at the nodal points -/
  χ : X.S → OpenPartialHomeomorph X.S ℂ
  /-- the matching of the directions at a nodal pair, `θ ↔ r θ⁻¹` -/
  r : X.S → X.S → Circle

namespace FloorData

variable {X : NodedSurface} {M : ℕ} (L : FloorData H X M)

/-- **A pair between two floors**: `x` is a positive puncture on its floor, `y` is a negative puncture on the next one, with the same periodic orbit, and the limits in the directions `θ` at `x` and `r θ⁻¹` at `y` are equal. -/
structure IsIfaceAt (x y : X.S) : Prop where
  floor : L.floor y = L.floor x + 1
  ends : ∃ P : orbits H, L.orbit x = some P ∧ L.orbit y = some P ∧ PubEnd X H true P.1 L.a L.u x ∧ PubEnd X H false P.1 L.a L.u y
  matching : ∃ q : Circle → Q, RayLim (fun z => L.u ((L.χ x).symm z)) q ∧ RayLim (fun z => L.u ((L.χ y).symm z)) fun θ => q (L.r x y * θ⁻¹)

/-- **A pair inside a floor**: the map is holomorphic at both points and has the same value. -/
structure IsNodeAt (J : H.CompatibleJ) (x y : X.S) : Prop where
  floor : L.floor x = L.floor y
  left : CylHol J.Jtilde X.j L.a L.u x
  right : CylHol J.Jtilde X.j L.a L.u y
  value : L.a x = L.a y ∧ L.u x = L.u y

/-- **The properties of the limit**, [BEHWZ], 10.2.3 and 10.2.4. -/
structure IsLimit (J : H.CompatibleJ) : Prop where
  pt_notMem : ∀ i, L.pt i ∉ X.nodalPts
  floor_const : IsLocallyConstant L.floor
  floor_le : ∀ x, L.floor x ≤ L.top
  hol : ∀ x ∉ X.nodalPts, x ∉ range L.pt → CylHol J.Jtilde X.j L.a L.u x
  chart : ∀ x ∈ X.nodalPts, X.IsHolChart (L.χ x) x
  node : ∀ x y, s(x, y) ∈ X.nodes → L.IsNodeAt J x y ∨ L.IsIfaceAt x y ∨ L.IsIfaceAt y x
  marked : ∀ i, L.kind i = none → CylHol J.Jtilde X.j L.a L.u (L.pt i)
  pos : ∀ i, L.kind i = some true → L.floor (L.pt i) = L.top ∧ ∃ P : orbits H, L.orbit (L.pt i) = some P ∧ PubEnd X H true P.1 L.a L.u (L.pt i)
  neg : ∀ i, L.kind i = some false → L.floor (L.pt i) = 0 ∧ ∃ P : orbits H, L.orbit (L.pt i) = some P ∧ PubEnd X H false P.1 L.a L.u (L.pt i)

/-! ## 2. The building -/

/-- The points of one kind. -/
def pts (k : Option Bool) : Set X.S := {x | ∃ i, L.kind i = k ∧ L.pt i = x}

/-- The condition of an interface: a nodal pair whose floors differ by one. -/
def Iface (x y : X.S) : Prop := s(x, y) ∈ X.nodes ∧ L.floor y = L.floor x + 1

/-- The punctures: the free ones, and the two points of each interface. -/
def Punct (x : X.S) : Prop := x ∈ L.pts (some true) ∨ x ∈ L.pts (some false) ∨ ∃ y, L.Iface x y ∨ L.Iface y x

open Classical in
/-- **The building.** -/
def building : BuildingData H X where
  neg := L.pts (some false)
  mark := L.pts none
  pos := L.pts (some true)
  top := L.top
  floor := L.floor
  orbit x := if L.Punct x then L.orbit x else none
  a := L.a
  u := L.u
  angle x y := {z | L.Iface x y ∧ ∃ ρ : ℝ, 0 < ρ ∧ X.dφ (L.χ x) x z.1 * X.dφ (L.χ y) y z.2 = (ρ : ℂ) * L.r x y}

theorem isIface_iff {x y : X.S} : L.building.IsIface x y ↔ L.Iface x y := Iff.rfl

theorem mem_punct {x : X.S} : x ∈ L.building.punct ↔ L.Punct x := by
  constructor
  · rintro ((h | ⟨y, h⟩) | (h | ⟨y, h⟩))
    exacts [Or.inl h, Or.inr (Or.inr ⟨y, Or.inl h⟩), Or.inr (Or.inl h), Or.inr (Or.inr ⟨y, Or.inr h⟩)]
  · rintro (h | h | ⟨y, h | h⟩)
    exacts [Or.inl (Or.inl h), Or.inr (Or.inl h), Or.inl (Or.inr ⟨y, h⟩), Or.inr (Or.inr ⟨y, h⟩)]

theorem building_orbit {x : X.S} (h : L.Punct x) : L.building.orbit x = L.orbit x := if_pos h

theorem disjoint_pts {k k' : Option Bool} (h : k ≠ k') : Disjoint (L.pts k) (L.pts k') :=
  disjoint_left.2 fun _ ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => h (by rw [← h1, ← h3, L.pt.injective (h2.trans h4.symm)])

theorem finite_pts (k : Option Bool) : (L.pts k).Finite := (finite_range L.pt).subset fun _ ⟨i, _, h⟩ => ⟨i, h⟩

theorem pts_subset (k : Option Bool) : L.pts k ⊆ range L.pt := fun _ ⟨i, _, h⟩ => ⟨i, h⟩

/-! ## 3. Directions -/

/-- **The limit in the direction of `v`**: if `u(ρ θ) → q(θ)` in the coordinate `φ` and `dφ(v)` is a positive multiple of `θ`, then `u` has the limit `q(θ)` along the ray through `v`. -/
theorem _root_.SFT.RayLim.isDirLimit {u : X.S → Q} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {q : Circle → Q} (h : RayLim (fun z => u (φ.symm z)) q) {v : E2} {ρ : ℝ} (hρ : 0 < ρ) {θ : Circle}
    (hv : X.dφ φ x v = (ρ : ℂ) * θ) : X.IsDirLimit u x v (q θ) := by
  set μ : ℂˣ := Units.mk0 ((θ⁻¹ : Circle) : ℂ) (Circle.coe_ne_zero _) with hμ
  obtain ⟨h1, h2⟩ := hφ.mulChart μ
  refine ⟨_, h1, ⟨ρ, hρ, (h2 v).trans ?_⟩, ?_⟩
  · rw [hv, hμ, Units.val_mk0, mul_left_comm, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]
  · have h3 : Tendsto (fun s : ℝ => (Real.exp (-(2 * Real.pi * s)), θ)) atTop (𝓝[>] 0 ×ˢ 𝓝 θ) := by
      refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => Real.exp_pos _⟩) tendsto_const_nhds
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity)))
    refine ((h θ).comp h3).congr fun s => ?_
    change u (φ.symm _) = u (φ.symm ((Homeomorph.mulLeft₀ (μ : ℂ) μ.ne_zero).symm _))
    congr 2
    rw [Homeomorph.mulLeft₀_symm_apply, hμ, Units.val_mk0, Circle.coe_inv, inv_inv, mul_comm]
    congr 1
    push_cast; congr 1; rw [Complex.ofReal_zero]; ring

/-- **The set of the pairs `(v, w)` with `dφ(v) dφ'(w) ∈ ℝ_{>0} r` is an angle.** -/
theorem isAngle_of_num {x y : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' y) (r : Circle) : X.IsAngle x y {z | ∃ ρ : ℝ, 0 < ρ ∧ X.dφ φ x z.1 * X.dφ φ' y z.2 = (ρ : ℂ) * r} := by
  obtain ⟨v, hv⟩ := hφ.dφ_surjective 1
  obtain ⟨w, hw⟩ := hφ'.dφ_surjective r
  have hv0 : v ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact zero_ne_one hv
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero] at hw; exact Circle.coe_ne_zero r hw.symm
  obtain ⟨r₀, hr₀, θ₀, h0⟩ := hφ.exists_dir hv0
  obtain ⟨r₁, hr₁, θ₁, h1⟩ := hφ'.exists_dir hw0
  refine ⟨v, w, hv0, hw0, ?_⟩
  ext z
  rw [mem_angleClass_iff hφ hφ' hr₀ hr₁ h0 h1]
  have h2 : (r : ℂ) = ((r₀ * r₁ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) := by
    have h3 : (r : ℂ) = X.dφ φ x v * X.dφ φ' y w := by rw [hv, hw, one_mul]
    rw [h3, h0, h1]
    have : (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I : ℂ) = -2 * Real.pi * θ₀ * Complex.I + -2 * Real.pi * θ₁ * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add]; push_cast; ring
  have h4 : 0 < r₀ * r₁ := mul_pos hr₀ hr₁
  constructor
  · rintro ⟨ρ, hρ, h5⟩
    exact ⟨ρ * (r₀ * r₁), mul_pos hρ h4, by rw [h5, h2]; push_cast; ring⟩
  · rintro ⟨ρ, hρ, h5⟩
    refine ⟨ρ / (r₀ * r₁), div_pos hρ h4, ?_⟩
    rw [h5, h2, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h4.ne']

/-- A complex number of the form `ρ θ`. -/
theorem exists_polar {z : ℂ} (hz : z ≠ 0) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : Circle, z = (ρ : ℂ) * θ :=
  ⟨‖z‖, norm_pos_iff.2 hz, Circle.exp z.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-! ## 4. The conditions of a building -/

variable {L}

/-- **At a pair the alternative is decided by the floors.** -/
theorem IsLimit.isIfaceAt (h : L.IsLimit J) {x y : X.S} (hxy : L.Iface x y) : L.IsIfaceAt x y := by
  rcases h.node x y hxy.1 with h1 | h1 | h1
  · have := hxy.2; have := h1.floor; omega
  · exact h1
  · have := hxy.2; have := h1.floor; omega

theorem IsLimit.isNodeAt (h : L.IsLimit J) {x y : X.S} (hxy : s(x, y) ∈ X.nodes) (hf : L.floor x = L.floor y) : L.IsNodeAt J x y := by
  rcases h.node x y hxy with h1 | h1 | h1
  · exact h1
  · have := h1.floor; omega
  · have := h1.floor; omega

/-- **The map is holomorphic off the punctures.** -/
theorem IsLimit.cylHol (h : L.IsLimit J) {x : X.S} (hx : ¬ L.Punct x) : CylHol J.Jtilde X.j L.a L.u x := by
  by_cases h1 : x ∈ X.nodalPts
  · obtain ⟨e, he, hxe⟩ := h1
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
    rcases h.node x y he with h2 | h2 | h2
    · exact h2.left
    · exact absurd (Or.inr (Or.inr ⟨y, Or.inl ⟨he, h2.floor⟩⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨y, Or.inr ⟨by rwa [Sym2.eq_swap], h2.floor⟩⟩)) hx
  · by_cases h2 : x ∈ range L.pt
    · obtain ⟨i, rfl⟩ := h2
      rcases hk : L.kind i with _ | _ | _
      · exact h.marked i hk
      · exact absurd (Or.inr (Or.inl ⟨i, hk, rfl⟩)) hx
      · exact absurd (Or.inl ⟨i, hk, rfl⟩) hx
    · exact h.hol x h1 h2

/-- The end at a positive puncture. -/
theorem IsLimit.end_pos (h : L.IsLimit J) {z : X.S} (hz : z ∈ L.building.posAll) : ∃ P : orbits H, L.orbit z = some P ∧ PubEnd X H true P.1 L.a L.u z := by
  rcases hz with ⟨i, hi, rfl⟩ | ⟨y, hy⟩
  · exact (h.pos i hi).2
  · obtain ⟨P, h1, -, h2, -⟩ := (h.isIfaceAt hy).ends
    exact ⟨P, h1, h2⟩

/-- The end at a negative puncture. -/
theorem IsLimit.end_neg (h : L.IsLimit J) {z : X.S} (hz : z ∈ L.building.negAll) : ∃ P : orbits H, L.orbit z = some P ∧ PubEnd X H false P.1 L.a L.u z := by
  rcases hz with ⟨i, hi, rfl⟩ | ⟨y, hy⟩
  · exact (h.neg i hi).2
  · obtain ⟨P, -, h1, -, h2⟩ := (h.isIfaceAt hy).ends
    exact ⟨P, h1, h2⟩

theorem Iface.nodal {x y : X.S} (hxy : L.Iface x y) : x ∈ X.nodalPts ∧ y ∈ X.nodalPts :=
  ⟨⟨_, hxy.1, Sym2.mem_mk_left _ _⟩, ⟨_, hxy.1, Sym2.mem_mk_right _ _⟩⟩

/-- The angle at an interface. -/
theorem building_angle {x y : X.S} (hxy : L.Iface x y) : L.building.angle x y = {z | ∃ ρ : ℝ, 0 < ρ ∧ X.dφ (L.χ x) x z.1 * X.dφ (L.χ y) y z.2 = (ρ : ℂ) * L.r x y} := by
  ext z; exact ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩

/-- **The number of the angle is `r`**, as in the definition of the convergence. -/
theorem angleNum {x y : X.S} (hxy : L.building.IsIface x y) : AngleNum X (L.building.angle x y) (L.χ x) (L.χ y) x y (L.r x y) := fun v w => by
  rw [building_angle hxy]; rfl

/-- **The limit is a holomorphic building**, [BEHWZ], 7.1, 7.2 and 10.2.4, without the condition of stability. -/
theorem IsLimit.isCurveBuilding (h : L.IsLimit J) : L.building.IsCurveBuilding J where
  finite_neg := L.finite_pts _
  finite_mark := L.finite_pts _
  finite_pos := L.finite_pts _
  neg_mark := L.disjoint_pts (by simp)
  neg_pos := L.disjoint_pts (by simp)
  mark_pos := L.disjoint_pts (by simp)
  free_nodal := disjoint_left.2 fun x hx hn => by
    have h1 : x ∈ range L.pt := by
      rcases hx with (hx | hx) | hx <;> exact L.pts_subset _ hx
    obtain ⟨i, rfl⟩ := h1
    exact h.pt_notMem i hn
  floor_const := h.floor_const
  floor_le := h.floor_le
  floor_node x y hxy := by
    rcases h.node x y hxy with h1 | h1 | h1
    · exact Or.inl h1.floor
    · exact Or.inr (Or.inl ⟨hxy, h1.floor⟩)
    · exact Or.inr (Or.inr ⟨by rwa [Sym2.eq_swap], h1.floor⟩)
  floor_neg := by rintro _ ⟨i, hi, rfl⟩; exact (h.neg i hi).1
  floor_pos := by rintro _ ⟨i, hi, rfl⟩; exact (h.pos i hi).1
  orbit_none x := by
    rw [mem_punct]
    refine ⟨fun h1 h2 => ?_, fun h1 => if_neg h1⟩
    rw [L.building_orbit h2] at h1
    rcases L.mem_punct.2 h2 with h3 | h3
    · obtain ⟨P, h4, -⟩ := h.end_pos h3; rw [h1] at h4; cases h4
    · obtain ⟨P, h4, -⟩ := h.end_neg h3; rw [h1] at h4; cases h4
  orbit_iface z z' hz := by
    obtain ⟨P, h1, h2, -⟩ := (h.isIfaceAt hz).ends
    rw [L.building_orbit (Or.inr (Or.inr ⟨z', Or.inl hz⟩)), L.building_orbit (Or.inr (Or.inr ⟨z, Or.inr hz⟩)), h1, h2]
  smooth_a x hx := (h.cylHol fun h1 => hx (L.mem_punct.2 h1)).smooth_a
  smooth_u x hx := (h.cylHol fun h1 => hx (L.mem_punct.2 h1)).smooth_u
  hol x hx v := (h.cylHol fun h1 => hx (L.mem_punct.2 h1)).holo v
  nodal x y hxy := (h.isNodeAt hxy.1 hxy.2).value
  end_pos z hz P hP := by
    obtain ⟨P', h1, h2⟩ := h.end_pos hz
    rw [L.building_orbit (L.mem_punct.1 (Or.inl hz)), h1] at hP
    cases hP; exact h2
  end_neg z hz P hP := by
    obtain ⟨P', h1, h2⟩ := h.end_neg hz
    rw [L.building_orbit (L.mem_punct.1 (Or.inr hz)), h1] at hP
    cases hP; exact h2
  angle_iface z z' hz := by
    obtain ⟨h1, h2⟩ := Iface.nodal hz
    rw [building_angle hz]
    exact isAngle_of_num (h.chart z h1) (h.chart z' h2) _
  angle_empty z z' hz := eq_empty_of_forall_notMem fun v hv => hz hv.1
  angle_match z z' v hv := by
    obtain ⟨hz, ρ, hρ, h3⟩ := hv
    obtain ⟨h1, h2⟩ := Iface.nodal hz
    obtain ⟨q, h4, h5⟩ := (h.isIfaceAt hz).matching
    have h6 : X.dφ (L.χ z) z v.1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h3
      exact mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero _) h3.symm
    obtain ⟨ρ₁, hρ₁, θ, h7⟩ := exists_polar h6
    refine ⟨q θ, h4.isDirLimit (h.chart z h1) hρ₁ h7, ?_⟩
    have h8 := h5.isDirLimit (h.chart z' h2) (v := v.2) (ρ := ρ / ρ₁) (div_pos hρ hρ₁) (θ := L.r z z' * θ⁻¹) (by
      have h9 : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast hρ₁.ne'
      have h11 : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rw [h7] at h3
      push_cast [Circle.coe_mul, Circle.coe_inv]
      field_simp
      linear_combination h3)
    have h12 : L.r z z' * (L.r z z' * θ⁻¹)⁻¹ = θ := by rw [mul_inv_rev, inv_inv, mul_comm, mul_assoc, inv_mul_cancel, mul_one]
    rwa [h12] at h8

/-- **A pair between two floors from the form of the ends in 10.2.3**: at `x` and `y` the map differs from trivial cylinders over the same orbit `P`, positive at `x` and negative at `y`, by remainders which decay with a rate above an admissible weight, and the
phases satisfy `m' = m + k ϑ` modulo `1`, where `r = e^{-2πi ϑ}` is the number of the angle. -/
theorem isIfaceAt_of_decaysOn [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) {x y : X.S} (hf : L.floor y = L.floor x + 1) {P : orbits H} (hx : L.orbit x = some P) (hy : L.orbit y = some P)
    (hhx : ∀ᶠ z in 𝓝[≠] x, CylHol J.Jtilde X.j L.a L.u z) (hhy : ∀ᶠ z in 𝓝[≠] y, CylHol J.Jtilde X.j L.a L.u z) (hφx : X.IsHolChart (L.χ x) x) (hφy : X.IsHolChart (L.χ y) y)
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {d : ℝ} (hd : IsAdmissibleWeight J P.1 d) (h2 : d < 2 * Real.pi) {c c' m m' S S' M' M'' μ μ' ϑ : ℝ} (hμ : d < μ) (hμ' : d < μ')
    (h : DecaysOn S M' μ False 0 fun p => ((L.a (X.polar (L.χ x) p), Φ (L.u (X.polar (L.χ x) p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn true * P.1.T) (sgnK true P.1.k) c m p)
    (h' : DecaysOn S' M'' μ' False 0 fun p => ((L.a (X.polar (L.χ y) p), Φ (L.u (X.polar (L.χ y) p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn false * P.1.T) (sgnK false P.1.k) c' m' p)
    (hm : (m' : S¹) = ((m + sgnK true P.1.k * ϑ : ℝ) : S¹)) (hr : L.r x y = Circle.exp (-(2 * Real.pi) * ϑ)) : L.IsIfaceAt x y where
  floor := hf
  ends := ⟨P, hx, hy, pubEnd_of_decaysOn hn P.2 hγ hΦ hhx hφx hd h2 hμ h, pubEnd_of_decaysOn hn P.2 hγ hΦ hhy hφy hd h2 hμ' h'⟩
  matching := by rw [hr]; exact exists_matching (b := true) hΦ (hd.1.trans hμ) (hd.1.trans hμ') h h' hm

/-! ## 5. The lists of points and the signature -/

/-- The points of one kind, in the order of `Fin M`. -/
def list (L : FloorData H X M) (k : Option Bool) : List X.S := ((List.finRange M).filter fun i => L.kind i = k).map L.pt

theorem nodup_list (k : Option Bool) : (L.list k).Nodup := ((List.nodup_finRange M).filter _).map L.pt.injective

theorem mem_list (k : Option Bool) (x : X.S) : x ∈ L.list k ↔ x ∈ L.pts k := by
  simp [list, pts]

theorem length_list (k : Option Bool) : (L.list k).length = Fintype.card {i // L.kind i = k} := by
  rw [list, List.length_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val, ← Multiset.coe_card]
  rfl

/-- **The building with its lists of points**, [BEHWZ], 7.2. -/
def ordered (L : FloorData H X M) (h : L.IsLimit J) : OrderedBuilding H J where
  X := X
  B := L.building
  curve := h.isCurveBuilding
  marks := L.list none
  negs := L.list (some false)
  poss := L.list (some true)
  nodup_marks := nodup_list _
  nodup_negs := nodup_list _
  nodup_poss := nodup_list _
  mem_marks := mem_list _
  mem_negs := mem_list _
  mem_poss := mem_list _

/-- **The signature of the limit**, [BEHWZ], 7.1, 7.2 and 10.2.4.  The hypotheses on the components are Stab 1 on each level and Stab 2; they come from the removal of the components without content and from the definition of the levels. -/
theorem IsLimit.hasSignature (h : L.IsLimit J) (h1 : ∀ i ≤ L.top, ∃ x, L.floor x = i ∧ ¬ L.building.IsVertCyl x) (h2 : ∀ x, L.building.IsConstOn x → ¬ L.building.IsUnstable x)
    {g : ℤ} (hg : X.genera = {g}) {μ : ℕ} (hμ : Fintype.card {i // L.kind i = none} = μ) : (L.ordered h).HasSignature g μ :=
  ⟨⟨h1, h2⟩, hg, (length_list _).trans hμ⟩

end FloorData

/-! ## 6. The genus -/

/-- The genus of a connected noded surface with marked points. -/
theorem genera_ofNodal_marked {m : ℕ} (Z : NodalSurface m) : (NodedSurface.ofNodal Z).genera = {Z.arithGenus} :=
  genera_ofNodal (NodalSurface.keepMarks Z ⟨Fin.elim0, fun i => i.elim0⟩)

/-- **The genus of the limit is the genus of the surfaces of the sequence**, [BEHWZ], 7.2. -/
theorem genera_of_gluedSeq {m : ℕ} {Y : ℕ → NodalSurface m} (D : GluedSeq Y) {k : ℕ} {g : ℤ} (hg : (NodedSurface.ofNodal (Y k)).genera = {g}) : (NodedSurface.ofNodal D.X).genera = {g} := by
  rw [genera_ofNodal_marked] at hg ⊢
  rw [← hg, ← SmallDiskStructure.arithGenus_gluedC D.𝒟 (D.c k) (D.k k) (D.agrees k), arithGenus_iso (D.iso k)]

end SFT.Compactness
