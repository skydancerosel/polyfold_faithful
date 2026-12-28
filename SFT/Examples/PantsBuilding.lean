import SFT.Examples.PantsEnds
import SFT.Examples.PantsMatrix
import SFT.Examples.MappingTorusIndexNumber
import SFT.Building.BuildingTheorem

/-!
# The curve as a building of height one

The curve of `PantsDescent.lean` with its ends from `PantsEnds.lean` is a stable building with one floor, without nodes and without marked points, in the sense of Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2: a holomorphic sphere with two negative punctures and one positive puncture.

* `PantsLift.HasEnds`: the section decays at the punctures with given weights.
* `PantsLift.Orb`: the periodic orbits at the three punctures.
* `PantsLift.data`, **`PantsLift.isBuilding`**: the building.
* **`PantsLift.isThreePointSphere`, `isHolomorphic`, `area_eq`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)
local notation "V2" => GWMemoir.StdE 1

namespace SFT

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd

namespace EigenBasis.PantsLift

local notation "pt" => Pants.pt

variable {A : SL(2, ℤ)} {e : EigenBasis A} (L : e.PantsLift)

/-- **The periodic orbits at the punctures**: `P₀` and `P₁` of period `1` through `(0, 0)` and `(0, v)`, and `P₂` of period `2` through `(0, B(1 + B)⁻¹ v)`. -/
structure Orb where
  P₀ : orbits (mappingTorusSH A)
  P₁ : orbits (mappingTorusSH A)
  P₂ : orbits (mappingTorusSH A)
  T₀ : P₀.1.T = 1
  T₁ : P₁.1.T = 1
  T₂ : P₂.1.T = 2
  mem₀ : ∃ γ ∈ P₀.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) 0
  mem₁ : ∃ γ ∈ P₁.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) L.v
  mem₂ : ∃ γ ∈ P₂.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) (L.Winf 1)

variable {L} (O : L.Orb)

/-- The orbit at a point. -/
def Orb.at_ (x : dom.S) : OrbitsStar (mappingTorusSH A) := open Classical in if x = pt 0 then some O.P₀ else if x = pt 1 then some O.P₁ else if x = inft then some O.P₂ else none

lemma pt01 : pt 1 ≠ pt 0 := fun h => one_ne_zero (pt_inj h)

lemma Orb.at_zero : O.at_ (pt 0) = some O.P₀ := if_pos rfl
lemma Orb.at_one : O.at_ (pt 1) = some O.P₁ := by rw [Orb.at_, if_neg pt01, if_pos rfl]
lemma Orb.at_inft : O.at_ inft = some O.P₂ := by rw [Orb.at_, if_neg (pt_ne_inft 0).symm, if_neg (pt_ne_inft 1).symm, if_pos rfl]
lemma Orb.at_none {x : dom.S} : O.at_ x = none ↔ x ∉ punct := by
  rw [Orb.at_, punct]
  split_ifs with h1 h2 h3 <;> simp_all

/-- **The data of the building.** -/
def data : BuildingData (mappingTorusSH A) dom where
  neg := {pt 0, pt 1}
  mark := ∅
  pos := {inft}
  top := 0
  floor _ := 0
  orbit := O.at_
  a := aM
  u := L.uM
  angle _ _ := ∅

theorem not_iface (z z' : dom.S) : ¬ (data O).IsIface z z' := fun h => absurd h.2 (by simp [data])
theorem posAll_eq : (data O).posAll = {inft} := by
  ext z; exact ⟨fun h => h.elim id fun ⟨z', h⟩ => absurd h (not_iface O z z'), Or.inl⟩
theorem negAll_eq : (data O).negAll = {pt 0, pt 1} := by
  ext z; exact ⟨fun h => h.elim id fun ⟨z', h⟩ => absurd h (not_iface O z' z), Or.inl⟩
theorem punct_eq : (data O).punct = punct := by
  rw [BuildingData.punct, posAll_eq, negAll_eq, punct]; ext x; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
theorem special_eq : (data O).special = punct := by
  rw [BuildingData.special, nodalPts_spheres, union_empty]
  change ({pt 0, pt 1} : Set dom.S) ∪ ∅ ∪ {inft} = _
  rw [union_empty, punct]; ext x; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto

theorem component_univ (x : dom.S) : connectedComponent x = univ := by
  have : ConnectedSpace dom.S := inferInstanceAs (ConnectedSpace (spheres Unit).S)
  exact PreconnectedSpace.connectedComponent_eq_univ x

/-- **The area** of the building is the integral of the area form of the solution. -/
theorem area_eq (x : dom.S) : (data O).area x = Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ) := by
  rw [BuildingData.area, component_univ, indicator_univ]
  exact surfaceIntegral_congr_finite (X := Xs) finite_punct fun y hy => L.pullOm_uM hy

/-- The decay of the section at the three punctures. -/
structure HasEnds (L : e.PantsLift) (O : L.Orb) (k : ℕ) (δ : OrbitsStar (mappingTorusSH A) → ℝ) : Prop where
  pos : ∀ P, 0 < δ P
  lt : ∀ P, δ P < 2 * Real.pi
  zero : P1WiEnd k (δ (some O.P₀)) fun p => L.ξ (dom.polar (chP (pt 0)) p)
  one : P1WiEnd k (δ (some O.P₁)) fun p => L.ξ (dom.polar (chP (pt 1)) p)
  infty : P1WiEnd k (δ (some O.P₂)) fun p => L.ξ (dom.polar (chP inft) p)

variable {k : ℕ} {δ : OrbitsStar (mappingTorusSH A) → ℝ}

theorem hasEnd {P : PeriodicOrbit E3 (MappingTorus A)} {δ ε : ℝ} (hk : 3 ≤ k) (hε : IsEndSign ε) {x : dom.S} (hx : x ∈ punct) (h : ∃ γ ∈ P.reps, dom.EndRep k δ ε P aM L.uM (chP x) 0 γ) : dom.HasEnd k δ ε P aM L.uM x := by
  obtain ⟨γ, h1, h2⟩ := h
  exact h2.hasEnd hε hk (Pants.exists_end hx).1 h1

theorem ncard_special (x : dom.S) : ((data O).special ∩ connectedComponent x).ncard = 3 := by
  rw [special_eq, component_univ, inter_univ, ncard_punct]

theorem not_unstable (x : dom.S) : ¬ (data O).IsUnstable x := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · rw [ncard_special] at h; omega
  · have := ncard_special O x
    rw [h, ncard_empty] at this; omega

theorem not_trivial (x : dom.S) : ¬ (data O).IsTrivialCyl x := by
  rintro ⟨-, z, -, z', -, hz, h, -⟩
  have := ncard_special O x
  rw [h, ncard_pair hz] at this; omega

/-- **The curve is a stable building**, for every class `k ≥ 3`. -/
theorem isBuilding (hk : 3 ≤ k) (h : HasEnds L O k δ) (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ)) : (data O).IsBuilding k δ := by
  have hnod : dom.nodalPts = ∅ := nodalPts_spheres
  have hsm : ∀ y ∉ punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ aM y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ L.uM y := fun y hy => by
    refine ⟨?_, L.smooth_uM hy⟩
    obtain ⟨z, h0, h1, rfl⟩ := not_punct.1 hy
    exact (d_aM h0 h1).1
  constructor
  case finite_neg => exact toFinite ({pt 0, pt 1} : Set dom.S)
  case finite_mark => exact finite_empty
  case finite_pos => exact finite_singleton _
  case neg_mark => exact disjoint_empty _
  case neg_pos =>
    refine disjoint_singleton_right.2 ?_
    rintro (h | h)
    · exact pt_ne_inft 0 h.symm
    · exact pt_ne_inft 1 h.symm
  case mark_pos => exact empty_disjoint _
  case free_nodal => rw [hnod]; exact disjoint_empty _
  case floor_const => exact IsLocallyConstant.const 0
  case floor_le => exact fun _ => le_rfl
  case floor_node => exact fun _ _ _ => Or.inl rfl
  case floor_neg => exact fun _ _ => rfl
  case floor_pos => exact fun _ _ => rfl
  case orbit_none => exact fun x => by rw [punct_eq]; exact O.at_none
  case orbit_iface => exact fun z z' h => absurd h (not_iface O z z')
  case continuousOn_a => rw [punct_eq]; exact fun y hy => (hsm y hy).1.continuousAt.continuousWithinAt
  case continuousOn_u => rw [punct_eq]; exact fun y hy => (hsm y hy).2.continuousAt.continuousWithinAt
  case regular =>
    intro x hx _
    rw [punct_eq] at hx
    have h1 := finite_punct.isClosed.isOpen_compl.mem_nhds hx
    exact ⟨isHlocNear_of_contMDiffAt hk (Filter.mem_of_superset h1 fun y hy => (hsm y hy).1), isHlocNear_of_contMDiffAt hk (Filter.mem_of_superset h1 fun y hy => (hsm y hy).2)⟩
  case nodal =>
    intro x y h
    have h1 := h.1; rw [nodes_spheres] at h1; exact absurd h1 (notMem_empty _)
  case end_pos =>
    intro z hz P hP
    rw [posAll_eq] at hz
    obtain rfl : z = inft := hz
    obtain rfl : O.P₂ = P := Option.some.inj (O.at_inft.symm.trans hP)
    exact hasEnd hk (Or.inl rfl) (by simp [punct]) (L.end_infty (by omega) (h.pos _).le (h.lt _) O.P₂.2 h.infty O.T₂ O.mem₂)
  case end_neg =>
    intro z hz P hP
    rw [negAll_eq] at hz
    rcases hz with rfl | hz
    · obtain rfl : O.P₀ = P := Option.some.inj (O.at_zero.symm.trans hP)
      exact hasEnd hk (Or.inr rfl) (by simp [punct]) (L.end_zero (by omega) (h.pos _).le (h.lt _) O.P₀.2 h.zero O.T₀ O.mem₀)
    · obtain rfl : z = pt 1 := hz
      obtain rfl : O.P₁ = P := Option.some.inj (O.at_one.symm.trans hP)
      exact hasEnd hk (Or.inr rfl) (by simp [punct]) (L.end_one (by omega) (h.pos _).le (h.lt _) O.P₁.2 h.one O.T₁ O.mem₁)
  case angle_iface => exact fun z z' h => absurd h (not_iface O z z')
  case angle_empty => exact fun _ _ _ => rfl
  case angle_match => exact fun _ _ v hv => absurd hv (notMem_empty v)
  case area_nonneg => exact fun x => by rw [area_eq]; exact hA
  case stable => exact fun x _ h => absurd h (not_unstable O x)
  case nontrivial => exact fun i hi => ⟨inft, (Nat.le_zero.1 hi).symm, not_trivial O _⟩

/-- **The curve as a building** for the weight sequence `δ`. -/
def building {δ : WeightSequence e.mappingTorusJ} (h : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ)
    (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ)) : Building (mappingTorusSH A) 3 (δ.δ 0).δ := ⟨dom, data O, isBuilding O le_rfl (h 0) hA⟩

section Building

variable {δ : WeightSequence e.mappingTorusJ} (h : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ)
  (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ))

theorem isLevel_building (m : ℕ) : (building O h hA).IsLevel δ m := Building.isLevel_iff.2 (isBuilding O (Nat.le_add_right 3 m) (h m) hA)

theorem isHolomorphic_building : (building O h hA).IsHolomorphic (J := e.mappingTorusJ) := fun y hy _ v => L.hol (by rw [← punct_eq O]; exact hy) v

theorem isThreePointSphere_building : (building O h hA).IsThreePointSphere where
  conn := inferInstanceAs (ConnectedSpace (spheres Unit).S)
  nodes := nodes_spheres
  euler := Building.nodalEuler_sphere
  special := by
    change (data O).special.ncard = 3
    rw [special_eq, ncard_punct]
  count := by
    change ({pt 0, pt 1} : Set dom.S).ncard + (∅ : Set dom.S).ncard + ({inft} : Set dom.S).ncard = 3
    rw [ncard_pair pt01.symm, ncard_empty, ncard_singleton]

end Building

end EigenBasis.PantsLift

namespace EigenBasis

variable {A : SL(2, ℤ)} (e : EigenBasis A)

/-! ## 2. The weights -/

/-- **The number `-Tμ` is an eigenvalue** of the asymptotic operator of a periodic orbit of period `T`. -/
theorem neg_mem_jSpectrum {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) : -(P.T * e.μ) ∈ jSpectrum e.mappingTorusJ P := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  obtain ⟨φ, h1, h2⟩ := e.exists_isFrameCoord hP hγ
  refine ⟨φ, ⟨γ, hγ, h1⟩, mem_specSet_iff.2 ⟨ContinuousMap.const _ (WithLp.toLp 2 fun _ => 1), fun h => ?_, fun t => ?_⟩⟩
  · have h3 := congrArg (fun v : V2 => v i0) (DFunLike.congr_fun h (0 : S¹))
    exact one_ne_zero h3
  · refine (hasDerivAt_const t (WithLp.toLp 2 fun _ => (1 : ℝ) : V2)).congr_deriv ?_
    rw [asymLoop, coverLoop_coe, h2.B_eq, ← P.k_mul_minPeriod]
    change (0 : V2) = (P.k : ℝ) • (-(P.minPeriod * e.μ) • sig (WithLp.toLp 2 fun _ => (1 : ℝ) : V2)) + -(P.k * P.minPeriod * e.μ) • (stdCS 1).J (WithLp.toLp 2 fun _ => (1 : ℝ) : V2)
    refine plane_ext ?_ ?_
    · change (0 : ℝ) = P.k * (-(P.minPeriod * e.μ) * sig (WithLp.toLp 2 fun _ => (1 : ℝ) : V2) i0) + -(P.k * P.minPeriod * e.μ) * (stdCS 1).J (WithLp.toLp 2 fun _ => (1 : ℝ) : V2) i0
      rw [sig_zero, stdCS_zero]; change (0 : ℝ) = P.k * (-(P.minPeriod * e.μ) * 1) + -(P.k * P.minPeriod * e.μ) * (-1); ring
    · change (0 : ℝ) = P.k * (-(P.minPeriod * e.μ) * sig (WithLp.toLp 2 fun _ => (1 : ℝ) : V2) i1) + -(P.k * P.minPeriod * e.μ) * (stdCS 1).J (WithLp.toLp 2 fun _ => (1 : ℝ) : V2) i1
      rw [sig_one, stdCS_one]; change (0 : ℝ) = P.k * (-(P.minPeriod * e.μ) * (-1)) + -(P.k * P.minPeriod * e.μ) * 1; ring

/-- **The weights at an orbit of period `T` are less than `Tμ`.** -/
theorem weight_lt (δ : WeightSequence e.mappingTorusJ) (m : ℕ) (P : orbits (mappingTorusSH A)) : (δ.δ m).δ (some P) < P.1.T * e.μ := by
  by_contra h
  push Not at h
  have h1 : 0 < P.1.T * e.μ := mul_pos P.1.T_pos e.pos
  exact (eq_empty_iff_forall_notMem.1 ((δ.δ m).admissible P).2) _ ⟨e.neg_mem_jSpectrum P.2, by linarith, by linarith⟩

/-! ## 3. Existence -/

open PantsLift in
/-- **The building for `v`**: for every vector `v` with `(1, v) ~ (0, v)` and `ω(v, B v) > 0`, for all periodic orbits `P₀, P₁, P₂` of the periods `1, 1, 2` through `(0, 0)`, `(0, v)` and
`(0, W)`, `W + B W = B v`, and for every weight sequence there is a holomorphic sphere with the negative ends `P₀`, `P₁` and the positive end `P₂`, on all levels; its area is `ω(v, B v)/(tr B + 2)`. -/
theorem exists_pantsBuilding (δ : WeightSequence e.mappingTorusJ) {v W : E3} (hv : t v = 0) (hc : proj (DeckGroup A) (v + ((1 : ℤ) : ℝ) • dt) = proj _ v) (hpos : 0 < stdOm 1 ![v, mapL A v])
    (hW : t W = 0) (hWv : W + mapL A W = mapL A v) {P₀ P₁ P₂ : orbits (mappingTorusSH A)} (T₀ : P₀.1.T = 1) (T₁ : P₁.1.T = 1) (T₂ : P₂.1.T = 2) (m₀ : ∃ γ ∈ P₀.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) 0)
    (m₁ : ∃ γ ∈ P₁.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) v) (m₂ : ∃ γ ∈ P₂.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) W) :
    ∃ (L : e.PantsLift) (O : L.Orb) (h : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ) (hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ)),
      L.v = v ∧ O.P₀ = P₀ ∧ O.P₁ = P₁ ∧ O.P₂ = P₂ ∧ ∀ x, (building O h hA).data.area x = stdOm 1 ![v, mapL A v] / ((A 0 0 + A 1 1 : ℤ) + 2) := by
  classical
  let o : dom.S → OrbitsStar (mappingTorusSH A) := fun x => if x = inft then some P₂ else if x = Pants.pt 0 then some P₀ else some P₁
  have o0 : o (Pants.pt 0) = some P₀ := by simp [o, pt_ne_inft 0]
  have o1 : o (Pants.pt 1) = some P₁ := by simp [o, pt_ne_inft 1, pt01]
  have o2 : o inft = some P₂ := if_pos rfl
  have hd : ∀ m, ∀ x ∈ punct, (δ.δ m).δ (o x) < e.μ * |limP x| := fun m x hx => by
    rcases hx with rfl | rfl | rfl
    · rw [o0, limP, if_neg (pt_ne_inft 0)]
      have := e.weight_lt δ m P₀
      rw [T₀] at this; simpa using this
    · rw [o1, limP, if_neg (pt_ne_inft 1)]
      have := e.weight_lt δ m P₁
      rw [T₁] at this; simpa using this
    · rw [o2, limP, if_pos rfl]
      have := e.weight_lt δ m P₂
      rw [T₂, mul_comm] at this; simpa using this
  obtain ⟨θ, ξ, a1, a2, -, a4⟩ := e.exists_pants (fun m x => (δ.δ m).δ (o x)) (fun x => (δ.δ 0).pos _) (fun x => δ.strictMono _) (fun m x => (δ.δ m).lt _) hd hv hpos
  let L : e.PantsLift := ⟨v, hv, hc, θ, ξ, a1⟩
  have hWi : L.Winf 1 = W := by
    have h1 : ∀ w, mapL A w = mapL (A ^ (1 : ℤ)) w := fun w => by rw [zpow_one]
    have hU : e.U W * (1 + Real.exp e.μ) = Real.exp e.μ * e.U v := by
      have := congrArg e.U hWv
      rw [map_add, h1, h1, e.U_map, e.U_map, Int.cast_one, one_mul] at this
      linarith
    have hS : e.S W * (1 + Real.exp (-e.μ)) = Real.exp (-e.μ) * e.S v := by
      have := congrArg e.S hWv
      rw [map_add, h1, h1, e.S_map, e.S_map, Int.cast_one, one_mul] at this
      linarith
    have n1 : 1 + Real.exp e.μ ≠ 0 := by positivity
    have n2 : 1 + Real.exp (-e.μ) ≠ 0 := by positivity
    rw [Winf, e.eq_of_t_eq_zero hW, mul_one, mul_one]
    congr 2
    · change e.U v * _ = _
      rw [mul_div_assoc', div_eq_iff n1, hU]; ring
    · change e.S v * _ = _
      rw [mul_div_assoc', div_eq_iff n2, hS]; ring
  let O : L.Orb := ⟨P₀, P₁, P₂, T₀, T₁, T₂, m₀, m₁, by rw [hWi]; exact m₂⟩
  have hE : ∀ m, HasEnds L O (3 + m) (δ.δ m).δ := fun m => by
    refine ⟨(δ.δ m).pos, (δ.δ m).lt, ?_, ?_, ?_⟩
    · have := (a2 (Pants.pt 0) (by simp [punct])).2 m
      rwa [o0] at this
    · have := (a2 (Pants.pt 1) (by simp [punct])).2 m
      rwa [o1] at this
    · have := (a2 inft (by simp [punct])).2 m
      rwa [o2] at this
  have hA : 0 ≤ Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ) := by
    refine le_of_le_of_eq ?_ a4.symm
    rw [Int.cast_add, ← Int.cast_add, e.trace_eq]
    positivity
  exact ⟨L, O, hE, hA, rfl, rfl, rfl, rfl, fun x => (area_eq O x).trans a4⟩

end EigenBasis

end SFT
