import SFT.Compactness.LimitBuilding
import SFT.Building.OrderedBreaking

/-!
# Holomorphic buildings as limits: the data

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1, 7.2 and 10.2.4.

* **`exists_floorData`**: each holomorphic building with numbered points is the building of data with the properties `IsLimit`; so these properties ask for no more than the definition of a building.
* `exists_floorData_breaking`: an example of height two, on an ellipsoid, with an interface and a free puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- At a puncture the limit along a ray is unique. -/
theorem dirLimit_unique {X : NodedSurface} {x : X.S} {a : X.S → ℝ} {u : X.S → Q} {P : PeriodicOrbit E Q} {b : Bool} {d : ℝ} (hd : 0 < d) (h2 : d < 2 * Real.pi) (h : X.HasEnd 3 d (sgn b) P a u x) (hh : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j a u y)
    {v : E2} (hv : v ≠ 0) {q q' : Q} (h3 : X.IsDirLimit u x v q) (h4 : X.IsDirLimit u x v q') : q = q' := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  obtain ⟨c, γ, hγ, h5⟩ := h.read (isEndSign_sgn b) (by norm_num) hd.le h2 (hh.mono fun y hy => hy.smooth_a.continuousAt) (hh.mono fun y hy => hy.smooth_u.continuousAt) hφ
  obtain ⟨r, hr, θ, h6⟩ := hφ.exists_dir hv
  rw [(h5.isDirLimit_iff (isEndSign_sgn b) le_rfl h2 hφ hr h6).1 h3, (h5.isDirLimit_iff (isEndSign_sgn b) le_rfl h2 hφ hr h6).1 h4]

/-- The limits in the directions at a puncture, in each coordinate. -/
theorem exists_rayLim {X : NodedSurface} {x : X.S} {a : X.S → ℝ} {u : X.S → Q} {P : orbits H} {b : Bool} (hn : 2 ≤ n) (δ : WeightSequence J) (h : PubEnd X H b P.1 a u x) (hh : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j a u y) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : X.IsHolChart φ x) : ∃ q : Circle → Q, RayLim (fun z => u (φ.symm z)) q := by
  have h1 := h.hasEnd hn P.2 hh ((δ.δ 0).admissible P) ((δ.δ 0).lt _)
  obtain ⟨γ, -, h2⟩ := exists_endLimit hn P.2 hh ((δ.δ 0).admissible P) ((δ.δ 0).lt _) h1 hφ
  exact ⟨_, rayLim_of_endLimit h2⟩

/-- **Each holomorphic building is the building of data with the properties of a limit**, for each numbering of its marked points and free punctures and all coordinates at the nodal points. -/
theorem exists_floorData (hn : 2 ≤ n) (δ : WeightSequence J) {X : NodedSurface} {B : BuildingData H X} (h : B.IsCurveBuilding J) {M : ℕ} (pt : Fin M ↪ X.S) (kind : Fin M → Option Bool)
    (hneg : B.neg = {x | ∃ i, kind i = some false ∧ pt i = x}) (hmark : B.mark = {x | ∃ i, kind i = none ∧ pt i = x}) (hpos : B.pos = {x | ∃ i, kind i = some true ∧ pt i = x})
    (χ : X.S → OpenPartialHomeomorph X.S ℂ) (hχ : ∀ x ∈ X.nodalPts, X.IsHolChart (χ x) x) :
    ∃ L : FloorData H X M, L.pt = pt ∧ L.kind = kind ∧ L.χ = χ ∧ L.IsLimit J ∧ L.building = B := by
  classical
  have hnod : ∀ {x y}, B.IsIface x y → x ∈ X.nodalPts ∧ y ∈ X.nodalPts := fun hxy => ⟨⟨_, hxy.1, Sym2.mem_mk_left _ _⟩, ⟨_, hxy.1, Sym2.mem_mk_right _ _⟩⟩
  have hr : ∀ x y, ∃ r, B.IsIface x y → AngleNum X (B.angle x y) (χ x) (χ y) x y r := fun x y => by
    by_cases hxy : B.IsIface x y
    · exact (exists_angleNum (h.angle_iface x y hxy) (hχ x (hnod hxy).1) (hχ y (hnod hxy).2)).imp fun _ h _ => h
    · exact ⟨1, fun h => absurd h hxy⟩
  choose r hr using hr
  let L : FloorData H X M := ⟨pt, kind, B.top, B.floor, B.a, B.u, B.orbit, χ, r⟩
  have hpun : ∀ x, L.Punct x ↔ x ∈ B.punct := fun x => by
    have e1 : x ∈ L.pts (some true) ↔ x ∈ B.pos := by rw [hpos]; rfl
    have e2 : x ∈ L.pts (some false) ↔ x ∈ B.neg := by rw [hneg]; rfl
    constructor
    · rintro (h1 | h1 | ⟨y, h1 | h1⟩)
      exacts [Or.inl (Or.inl (e1.1 h1)), Or.inr (Or.inl (e2.1 h1)), Or.inl (Or.inr ⟨y, h1⟩), Or.inr (Or.inr ⟨y, h1⟩)]
    · rintro ((h1 | ⟨y, h1⟩) | (h1 | ⟨y, h1⟩))
      exacts [Or.inl (e1.2 h1), Or.inr (Or.inr ⟨y, Or.inl h1⟩), Or.inr (Or.inl (e2.2 h1)), Or.inr (Or.inr ⟨y, Or.inr h1⟩)]
  have hiface : ∀ x y, B.IsIface x y → L.IsIfaceAt x y := fun x y hxy => by
    have hx : x ∈ B.posAll := Or.inr ⟨y, hxy⟩
    have hy : y ∈ B.negAll := Or.inr ⟨x, hxy⟩
    obtain ⟨P, hP⟩ := h.exists_orbit (Or.inl hx)
    have hP' : B.orbit y = some P := (h.orbit_iface x y hxy).symm.trans hP
    have h1 := h.end_pos x hx P hP
    have h2 := h.end_neg y hy P hP'
    obtain ⟨h3, h4⟩ := hnod hxy
    obtain ⟨q, hq⟩ := exists_rayLim hn δ h1 (h.eventually_cylHol x) (hχ x h3)
    obtain ⟨q', hq'⟩ := exists_rayLim hn δ h2 (h.eventually_cylHol y) (hχ y h4)
    refine ⟨hxy.2, ⟨P, hP, hP', h1, h2⟩, q, hq, ?_⟩
    have e : q' = fun θ => q (r x y * θ⁻¹) := funext fun θ => by
      obtain ⟨v, hv⟩ := (hχ x h3).dφ_surjective ((r x y * θ⁻¹ : Circle) : ℂ)
      obtain ⟨w, hw⟩ := (hχ y h4).dφ_surjective (θ : ℂ)
      have hv0 : v ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact Circle.coe_ne_zero _ hv.symm
      have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero] at hw; exact Circle.coe_ne_zero _ hw.symm
      have h5 : (v, w) ∈ B.angle x y := (hr x y hxy v w).2 ⟨1, one_pos, by rw [hv, hw, ← Circle.coe_mul, inv_mul_cancel_right, Complex.ofReal_one, one_mul]⟩
      obtain ⟨q₀, h6, h7⟩ := h.angle_match x y _ h5
      have h8 := dirLimit_unique ((δ.δ 0).pos _) ((δ.δ 0).lt _) (h1.hasEnd hn P.2 (h.eventually_cylHol x) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)) (h.eventually_cylHol x) hv0 h6 (hq.isDirLimit (hχ x h3) one_pos (by rw [hv, Complex.ofReal_one, one_mul]))
      have h9 := dirLimit_unique ((δ.δ 0).pos _) ((δ.δ 0).lt _) (h2.hasEnd hn P.2 (h.eventually_cylHol y) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)) (h.eventually_cylHol y) hw0 h7 (hq'.isDirLimit (hχ y h4) one_pos (by rw [hw, Complex.ofReal_one, one_mul]))
      exact h9.symm.trans h8
    rw [← e]; exact hq'
  have hnot : ∀ x ∉ B.punct, CylHol J.Jtilde X.j B.a B.u x := fun x hx => h.cylHol hx
  refine ⟨L, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨fun i hi => ?_, h.floor_const, h.floor_le, fun x h1 h2 => hnot x fun h3 => ?_, hχ, fun x y hxy => ?_, fun i hi => hnot _ fun h3 => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · refine disjoint_left.1 h.free_nodal ?_ hi
      rcases hk : kind i with _ | _ | _
      · exact Or.inl (Or.inr (by rw [hmark]; exact ⟨i, hk, rfl⟩))
      · exact Or.inl (Or.inl (by rw [hneg]; exact ⟨i, hk, rfl⟩))
      · exact Or.inr (by rw [hpos]; exact ⟨i, hk, rfl⟩)
    · rcases (hpun x).2 h3 with ⟨i, -, h4⟩ | ⟨i, -, h4⟩ | ⟨y, h4 | h4⟩
      exacts [h2 ⟨i, h4⟩, h2 ⟨i, h4⟩, h1 (hnod h4).1, h1 (hnod h4).2]
    · by_cases hf : B.floor x = B.floor y
      · have hN : ∀ z z', s(z, z') ∈ X.nodes → B.floor z = B.floor z' → CylHol J.Jtilde X.j B.a B.u z := fun z z' hz hf => hnot z fun h3 => by
          have hzn : z ∈ X.nodalPts := ⟨_, hz, Sym2.mem_mk_left _ _⟩
          have huniq : ∀ w, s(z, w) ∈ X.nodes → w = z' := fun w hw => by
            have h5 := X.disjoint _ hw _ hz z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            exact Sym2.congr_right.1 h5
          rcases h3 with (h3 | ⟨w, h3⟩) | (h3 | ⟨w, h3⟩)
          · exact disjoint_left.1 h.free_nodal (Or.inr h3) hzn
          · have h6 := h3.2; rw [huniq w h3.1] at h6; omega
          · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inl h3)) hzn
          · have h6 := h3.2; rw [huniq w (by rw [Sym2.eq_swap]; exact h3.1)] at h6; omega
        exact Or.inl ⟨hf, hN x y hxy hf, hN y x (by rwa [Sym2.eq_swap]) hf.symm, h.nodal x y ⟨hxy, hf⟩⟩
      · rcases h.floor_node x y hxy with h1 | h1 | h1
        exacts [absurd h1 hf, Or.inr (Or.inl (hiface x y h1)), Or.inr (Or.inr (hiface y x h1))]
    · have hm : pt i ∈ B.mark := by rw [hmark]; exact ⟨i, hi, rfl⟩
      rcases h3 with (h3 | ⟨w, h3⟩) | (h3 | ⟨w, h3⟩)
      · exact disjoint_left.1 h.mark_pos hm h3
      · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inr hm)) (hnod h3).1
      · exact disjoint_left.1 h.neg_mark h3 hm
      · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inr hm)) (hnod h3).2
    · have hm : pt i ∈ B.pos := by rw [hpos]; exact ⟨i, hi, rfl⟩
      obtain ⟨P, hP⟩ := h.exists_orbit (Or.inl (Or.inl hm))
      exact ⟨h.floor_pos _ hm, P, hP, h.end_pos _ (Or.inl hm) P hP⟩
    · have hm : pt i ∈ B.neg := by rw [hneg]; exact ⟨i, hi, rfl⟩
      obtain ⟨P, hP⟩ := h.exists_orbit (Or.inr (Or.inl hm))
      exact ⟨h.floor_neg _ hm, P, hP, h.end_neg _ (Or.inl hm) P hP⟩
  · have e1 : L.building.orbit = B.orbit := funext fun x => by
      by_cases hx : L.Punct x
      · exact L.building_orbit hx
      · exact (if_neg hx).trans ((h.orbit_none x).2 fun h1 => hx ((hpun x).2 h1)).symm
    have e2 : L.building.angle = B.angle := funext fun x => funext fun y => by
      by_cases hxy : B.IsIface x y
      · ext z
        rw [FloorData.building_angle (L := L) hxy]
        exact (hr x y hxy z.1 z.2).symm
      · rw [h.angle_empty x y hxy]
        exact eq_empty_of_forall_notMem fun z hz => hxy hz.1
    obtain ⟨neg, mark, pos, top, floor, orbit, a, u, angle⟩ := B
    simp only at hneg hmark hpos
    subst hneg hmark hpos
    exact congrArg₂ (fun o g => (⟨_, _, _, top, floor, o, a, u, g⟩ : BuildingData H X)) e1 e2

open Ellipsoid in
/-- **Example of height two**: on the ellipsoid with the weights `1`, `√2` there are data with one free positive puncture and one pair between two floors, whose building has the signature `(0, 0)`. -/
theorem exists_floorData_breaking : ∃ (b : ℝ) (hb : 1 ≤ b) (L : FloorData (ellSH hb) brkX 1) (h : L.IsLimit (ellCJ hb)), (ellSH hb).IsNondegenerate ∧ (L.ordered h).HasSignature 0 0 ∧ L.top = 1 ∧ (L.ordered h).poss.length = 1 ∧ ∃ x y, L.IsIfaceAt x y := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h3 := irrational_sqrt_two
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ h1) (isNondegenerate_ell h1 h3)
  have hB := isPubBuilding_brkB h1 h2 h3
  have hs := (BuildingData.isPubBuilding_iff_stab le_rfl δ).1 hB
  choose χ hχ using fun x => brkX.exists_isHolChart x
  obtain ⟨L, e1, e2, -, hL, e3⟩ := exists_floorData le_rfl δ hs.1 (M := 1) ⟨fun _ => bp true inftyS, fun i j _ => Subsingleton.elim i j⟩ (fun _ => some true)
    (by ext x; exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩) (by ext x; exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩) (by
    ext x
    exact ⟨fun h => ⟨0, rfl, Eq.symm h⟩, fun ⟨_, _, h⟩ => Eq.symm h⟩) χ fun x _ => hχ x
  have et : L.top = 1 := congrArg BuildingData.top e3
  have ef : L.floor = (brkB h1).floor := congrArg BuildingData.floor e3
  refine ⟨√2, h1, L, hL, isNondegenerate_ell h1 h3, hL.hasSignature (fun i hi => ?_) (fun x a1 a2 => ?_) genera_brkX ?_, et, ?_, bp false inftyS, bp true zeroS, hL.isIfaceAt ⟨rfl, ?_⟩⟩
  · rw [e3, ef]; exact hs.2.2 i (hi.trans_eq et)
  · rw [e3] at a1 a2; exact hs.2.1 x a2 a1
  · rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨i, hi⟩ => by have h4 := congrFun e2 i; rw [hi] at h4; cases h4⟩
  · change (L.list (some true)).length = 1
    rw [FloorData.length_list, e2]; simp
  · rw [ef]; rfl

end SFT.Compactness
