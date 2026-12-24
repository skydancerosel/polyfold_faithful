import SFT.Building.BuildingWitness
import SFT.Building.Decoration

/-!
# Stable buildings of any height

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

Let `P = ([γ], T, k)` be a periodic orbit of a stable Hamiltonian structure on `Q`, `q₀ ∈ Q`, and `m ≥ 0`. The floors are `0, …, m`. On each
floor there are two spheres: a trivial cylinder `(s, t) ↦ (Ts, γ(kt))` over `P`, and the constant `(0, q₀)` with three marked points. The
positive puncture of the cylinder on the floor `i` and the negative puncture of the one on the floor `i + 1` are an interface pair.

* **`NodedSurface.exists_matching_angle`**: if the same orbit is the limit at a positive puncture `x` and at a negative puncture `y`, there is
  an angle at `(x, y)` which matches: `u` has the same limits along the two rays, for all pairs of decorations in the angle.
* `towerSurface m`, `towerData P γ q₀ m`.
* **`isBuilding_tower`**, **`towerBuilding`**: this is a stable building of height `m + 1`.
* **`exists_building_height_two`**: on the closed manifold `S³` with a non-degenerate structure, a building of height two with one interface
  pair, over an orbit with covering number `2`.

**What the example shows.** The conditions at the interfaces, `orbit_iface`, `angle_iface` and `angle_match`, are satisfied together with the
other conditions of `IsBuilding` for a building which has interface pairs. All areas are `0`, and there are no nodes inside the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Matching angles exist -/

/-- **Existence of a matching angle** at a pair of a positive and a negative puncture with the same orbit. -/
theorem NodedSurface.exists_matching_angle [T2Space Q] {X : NodedSurface} {k : ℕ} {δ δ' : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ}
    {u : X.S → Q} {x y : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} {c c' : ℝ} {γ γ' : EmbeddedLoop E Q} (hk : 3 ≤ k)
    (hδ : δ < 2 * Real.pi) (hδ' : δ' < 2 * Real.pi) (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' y) (hγ : γ ∈ P.reps)
    (hγ' : γ' ∈ P.reps) (h : X.EndRep k δ 1 P a u φ c γ) (h' : X.EndRep k δ' (-1) P a u φ' c' γ') :
    ∃ A, X.IsAngle x y A ∧ ∀ v ∈ A, ∃ q, X.IsDirLimit u x v.1 q ∧ X.IsDirLimit u y v.2 q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E2)
  obtain ⟨r₀, hr₀, θ₀, hv0⟩ := hφ.exists_dir hv
  obtain ⟨r₁, hr₁, θ₁, hw0⟩ := hφ'.exists_dir hv
  obtain ⟨b, rfl⟩ := exists_loopRot hγ hγ'
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  have hk0 : (P.k : ℝ) ≠ 0 := by have := P.one_le; positivity
  set θ : ℝ := θ₁ + (P.k * θ₀ - b) / P.k with hθ
  have hw : X.rot y θ v ≠ 0 := fun h0 => by
    have h1 := hφ'.dφ_rot θ v
    rw [h0, map_zero, eq_comm, mul_eq_zero] at h1
    exact h1.elim (Complex.exp_ne_zero _) fun h2 => hv (hφ'.dφ_injective (h2.trans (map_zero _).symm))
  have h1 := (h.isDirLimit_iff (Or.inl rfl) hk hδ hφ hr₀ hv0).2 rfl
  have h2 := (h'.isDirLimit_rot (Or.inr rfl) hk hδ' hφ' hr₁ hw0 one_pos θ).2 rfl
  rw [one_smul, loopRot_apply] at h2
  have h3 : ((-1 * P.k * (θ₁ - θ) : ℝ) : S¹) + ((b : ℝ) : S¹) = ((1 * P.k * θ₀ : ℝ) : S¹) := by
    rw [← AddCircle.coe_add, hθ]; congr 1; field_simp; ring
  rw [show (QuotientAddGroup.mk b : S¹) = ((b : ℝ) : S¹) from rfl, h3] at h2
  exact ⟨_, ⟨v, _, hv, hw, rfl⟩, isDirLimit_match hk hδ hδ' hφ hφ' hγ (loopRot_mem hγ _) h h' hv hw h1 h2⟩

/-! ## 2. The data -/

/-- The index set of the components: the floor, and `false` for the cylinder, `true` for the constant sphere. -/
abbrev TowerIndex (m : ℕ) : Type := Fin (m + 1) × Bool

/-- The cylinder on the floor `i`. -/
def cp {m : ℕ} (i : Fin (m + 1)) (p : S2) : (spheres (TowerIndex m)).S := sp (i, false) p

/-- The constant sphere on the floor `i`. -/
def dp {m : ℕ} (i : Fin (m + 1)) (p : S2) : (spheres (TowerIndex m)).S := sp (i, true) p

theorem cp_inj {m : ℕ} {i j : Fin (m + 1)} {p q : S2} : cp i p = cp j q ↔ i = j ∧ p = q := by
  rw [cp, cp, sp_inj, Prod.mk.injEq]; simp

theorem cp_ne_dp {m : ℕ} {i j : Fin (m + 1)} {p q : S2} : cp i p ≠ dp j q := fun h => by
  have := congrArg Prod.snd (sp_inj.1 h).1; simp at this

theorem tower_surj {m : ℕ} (x : (spheres (TowerIndex m)).S) : ∃ i p, x = cp i p ∨ x = dp i p := by
  obtain ⟨⟨i, b⟩, p, rfl⟩ := sp_surj x
  cases b with
  | false => exact ⟨i, p, Or.inl rfl⟩
  | true => exact ⟨i, p, Or.inr rfl⟩

/-- The interface pairs. -/
def towerNodes (m : ℕ) : Set (Sym2 (spheres (TowerIndex m)).S) := range fun i : Fin m => s(cp i.castSucc zeroS, cp i.succ inftyS)

theorem towerNodes_disjoint {m : ℕ} : ∀ p ∈ towerNodes m, ∀ q ∈ towerNodes m, ∀ x, x ∈ p → x ∈ q → p = q := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x hx hx'
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hx' with h | h
  · rw [Fin.castSucc_injective _ (cp_inj.1 h).1]
  · exact absurd (cp_inj.1 h).2 zeroS_ne_inftyS
  · exact absurd (cp_inj.1 h).2.symm zeroS_ne_inftyS
  · rw [Fin.succ_injective _ (cp_inj.1 h).1]

/-- The `2(m+1)` spheres with the interface pairs. -/
def towerSurface (m : ℕ) : NodedSurface :=
  nodedSpheres (TowerIndex m) (towerNodes m) (finite_range _)
    (by rintro _ ⟨i, rfl⟩ h; exact zeroS_ne_inftyS (cp_inj.1 (Sym2.mk_isDiag_iff.1 h)).2) towerNodes_disjoint

/-- The data without angles. -/
def towerData₀ (P : orbits H) (γ : EmbeddedLoop E Q) (q₀ : Q) (m : ℕ) : BuildingData H (towerSurface m) where
  neg := {cp 0 inftyS}
  mark := {x | ∃ i, ∃ p ∈ ({zeroS, inftyS, zetaS.symm 1} : Set S2), x = dp i p}
  pos := {cp (Fin.last m) zeroS}
  top := m
  floor x := x.1.1
  orbit x := open Classical in if ∃ i, x = cp i zeroS ∨ x = cp i inftyS then some P else none
  a x := if x.1.2 then 0 else P.1.T * (cyl (zetaS x.2)).1
  u x := if x.1.2 then q₀ else coverCurve γ P.1.k (cyl (zetaS x.2)).2
  angle _ _ := ∅

section Data

variable (P : orbits H) (γ : EmbeddedLoop E Q) (q₀ : Q) (m : ℕ)

local notation "B₀" => towerData₀ P γ q₀ m

theorem tower_iface (z z' : (towerSurface m).S) :
    (B₀).IsIface z z' ↔ ∃ i : Fin m, z = cp i.castSucc zeroS ∧ z' = cp i.succ inftyS := by
  constructor
  · rintro ⟨⟨i, hi⟩, hf⟩
    refine ⟨i, ?_⟩
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have h1 : (i.castSucc : ℕ) = (i.succ : ℕ) + 1 := hf
      simp at h1; omega
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨⟨i, rfl⟩, rfl⟩

theorem tower_posAll : (B₀).posAll = {x | ∃ i, x = cp i zeroS} := by
  ext x
  constructor
  · rintro (h | ⟨z', h⟩)
    · exact ⟨_, h⟩
    · obtain ⟨i, h1, -⟩ := (tower_iface P γ q₀ m _ _).1 h
      exact ⟨_, h1⟩
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr ⟨_, (tower_iface P γ q₀ m _ _).2 ⟨i, rfl, rfl⟩⟩

theorem tower_negAll : (B₀).negAll = {x | ∃ i, x = cp i inftyS} := by
  ext x
  constructor
  · rintro (h | ⟨z', h⟩)
    · exact ⟨_, h⟩
    · obtain ⟨i, -, h1⟩ := (tower_iface P γ q₀ m _ _).1 h
      exact ⟨_, h1⟩
  · rintro ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨_, (tower_iface P γ q₀ m _ _).2 ⟨i, rfl, rfl⟩⟩

theorem tower_punct (x : (towerSurface m).S) : x ∈ (B₀).punct ↔ ∃ i, x = cp i zeroS ∨ x = cp i inftyS := by
  rw [BuildingData.punct, tower_posAll, tower_negAll]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    exacts [⟨i, Or.inl h⟩, ⟨i, Or.inr h⟩]
  · rintro ⟨i, h | h⟩
    exacts [Or.inl ⟨i, h⟩, Or.inr ⟨i, h⟩]

theorem tower_nodalPts {x : (towerSurface m).S} (h : x ∈ (towerSurface m).nodalPts) : x ∈ (B₀).punct := by
  obtain ⟨p, ⟨i, rfl⟩, hx⟩ := h
  refine (tower_punct P γ q₀ m x).2 ?_
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  exacts [⟨_, Or.inl rfl⟩, ⟨_, Or.inr rfl⟩]

theorem tower_special (x : (towerSurface m).S) : x ∈ (B₀).special ↔ x ∈ (B₀).punct ∨ x ∈ (B₀).mark := by
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (tower_nodalPts P γ q₀ m h)
  · rintro (h | h)
    · exact BuildingData.punct_subset_special h
    · exact Or.inl (Or.inl (Or.inr h))

theorem tower_special_false (i : Fin (m + 1)) (p : S2) :
    (B₀).special ∩ connectedComponent (α := (towerSurface m).S) (cp i p) = {cp i zeroS, cp i inftyS} := by
  have hC : connectedComponent (α := (towerSurface m).S) (cp i p) = range (cp i) := component_sp (I := TowerIndex m) (i, false) p
  rw [hC]
  ext x
  constructor
  · rintro ⟨h, q, rfl⟩
    rcases (tower_special P γ q₀ m _).1 h with h | ⟨j, r, -, h⟩
    · obtain ⟨j, h | h⟩ := (tower_punct P γ q₀ m _).1 h
      · exact Or.inl (by rw [(cp_inj.1 h).2])
      · exact Or.inr (by rw [(cp_inj.1 h).2]; rfl)
    · exact absurd h cp_ne_dp
  · rintro (rfl | rfl)
    · exact ⟨(tower_special P γ q₀ m _).2 (Or.inl ((tower_punct P γ q₀ m _).2 ⟨i, Or.inl rfl⟩)), _, rfl⟩
    · exact ⟨(tower_special P γ q₀ m _).2 (Or.inl ((tower_punct P γ q₀ m _).2 ⟨i, Or.inr rfl⟩)), _, rfl⟩

theorem tower_special_true (i : Fin (m + 1)) (p : S2) :
    dp i '' {zeroS, inftyS, zetaS.symm 1} ⊆ (B₀).special ∩ connectedComponent (α := (towerSurface m).S) (dp i p) := by
  have hC : connectedComponent (α := (towerSurface m).S) (dp i p) = range (dp i) := component_sp (I := TowerIndex m) (i, true) p
  rw [hC]
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(tower_special P γ q₀ m _).2 (Or.inr ⟨i, q, hq, rfl⟩), q, rfl⟩

/-- Off the punctures the map is smooth, and `u*ω = 0`. -/
theorem tower_smooth {x : (towerSurface m).S} (hx : x ∉ (B₀).punct) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (B₀).a x ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (B₀).u x ∧ pullOm H.om (B₀).u x = 0 := by
  obtain ⟨i, p, rfl | rfl⟩ := tower_surj x
  · have h0 : p ≠ zeroS := fun h => hx ((tower_punct P γ q₀ m _).2 ⟨i, Or.inl (by rw [h])⟩)
    have h1 : p ≠ inftyS := fun h => hx ((tower_punct P γ q₀ m _).2 ⟨i, Or.inr (by rw [h])⟩)
    have hz : p ∈ zetaS.source := mem_zetaS_source.2 h1
    have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (zetaS : S2 → ℂ) p := holChart_zetaS.smooth p hz
    have hn := zetaS_ne_zero hz h0
    refine ⟨(contMDiffAt_sp_iff (I := TowerIndex m)).2 ?_, (contMDiffAt_sp_iff (I := TowerIndex m)).2 ?_, ?_⟩
    · exact contMDiffAt_cyl hs hn (G := fun q => P.1.T * q.1) (contDiff_const.mul contDiff_fst).contMDiff fun _ _ => rfl
    · exact contMDiffAt_cyl hs hn (G := fun q => coverCurve γ P.1.k q.2)
        ((contMDiff_coverCurve γ _).comp contDiff_snd.contMDiff) fun _ _ => coverCurve_add_one _ _ _
    · have h2 := pullOm_cyl (om := H.om) hs hn (contMDiff_coverCurve γ P.1.k) (coverCurve_add_one γ _)
      have key : ∀ f : (spheres (TowerIndex m)).S → Q, (∀ q, f (sp (i, false) q) = coverCurve γ P.1.k (cyl (zetaS q)).2) →
          pullOm H.om f (sp (i, false) p) = 0 := fun f hf => by
        have h3 := mfderiv_sp (E := E) (i := (i, false)) (f := f) hf p
        ext a b
        have h4 := congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T a b) h2
        rw [pullOm_apply] at h4 ⊢
        rw [h3, hf]
        exact h4
      exact key (B₀).u fun _ => rfl
  · refine ⟨(contMDiffAt_sp_iff (I := TowerIndex m)).2 (contMDiffAt_const (c := (0 : ℝ))),
      (contMDiffAt_sp_iff (I := TowerIndex m)).2 (contMDiffAt_const (c := q₀)), pullOm_eq_zero ?_⟩
    refine (mfderiv_sp (I := TowerIndex m) (i := (i, true)) (g := fun _ => q₀) (fun _ => rfl) p).trans ?_
    exact mfderiv_const

theorem tower_finite_punct : (B₀).punct.Finite := by
  refine ((finite_range fun i : Fin (m + 1) => (cp i zeroS : (towerSurface m).S)).union
    (finite_range fun i : Fin (m + 1) => (cp i inftyS : (towerSurface m).S))).subset fun x hx => ?_
  obtain ⟨i, rfl | rfl⟩ := (tower_punct P γ q₀ m x).1 hx
  exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]

theorem tower_area (x : (towerSurface m).S) : (B₀).area x = 0 := by
  have h1 : (B₀).area x = (towerSurface m).surfaceIntegral fun _ => 0 :=
    surfaceIntegral_congr (tower_finite_punct P γ q₀ m) fun y hy => by
      by_cases hyC : y ∈ connectedComponent x
      · rw [indicator_of_mem hyC, (tower_smooth P γ q₀ m hy).2.2]
      · rw [indicator_of_notMem hyC]
  rw [h1]
  simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral]

theorem tower_end_pos (hγ : γ ∈ P.1.reps) (k : ℕ) (δ : ℝ) (i : Fin (m + 1)) :
    (towerSurface m).HasEnd k δ 1 P.1 (B₀).a (B₀).u (cp i zeroS) := by
  refine ⟨_, 0, isPolar_zeta (I := TowerIndex m) (i, false) 0, 0, γ, hγ, memH_cut_zero k δ 0 fun p => ?_,
    fun f _ => memH_cut_zero k δ 0 fun p => ?_⟩
  · have h1 : (B₀).a ((towerSurface m).polar (liftChart (I := TowerIndex m) (i, false) zetaS) p) =
      P.1.T * (cyl (zetaS (zetaS.symm (expPolar p)))).1 := congrArg (B₀).a (polar_zeta (I := TowerIndex m) (i, false) p)
    rw [h1, zetaS_symm_apply, cyl_expPolar_fst]; ring
  · have h1 : (B₀).u ((towerSurface m).polar (liftChart (I := TowerIndex m) (i, false) zetaS) p) =
      coverCurve γ P.1.k (cyl (zetaS (zetaS.symm (expPolar p)))).2 := congrArg (B₀).u (polar_zeta (I := TowerIndex m) (i, false) p)
    rw [h1, zetaS_symm_apply,
      per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _), one_mul, coverCurve, sub_self]

theorem tower_end_neg (hγ : γ ∈ P.1.reps) (k : ℕ) (δ : ℝ) (i : Fin (m + 1)) :
    (towerSurface m).HasEnd k δ (-1) P.1 (B₀).a (B₀).u (cp i inftyS) := by
  refine ⟨_, 0, isPolar_eta (I := TowerIndex m) (i, false) 0, 0, γ, hγ, memH_cut_zero k δ 0 fun p => ?_,
    fun f _ => memH_cut_zero k δ 0 fun p => ?_⟩
  · have h1 : (B₀).a ((towerSurface m).polar (liftChart (I := TowerIndex m) (i, false) etaS) p) =
      P.1.T * (cyl (zetaS (zetaS.symm (expPolar (-p))))).1 := congrArg (B₀).a (polar_eta (I := TowerIndex m) (i, false) p)
    rw [h1, zetaS_symm_apply, cyl_expPolar_fst, Prod.fst_neg]; ring
  · have h1 : (B₀).u ((towerSurface m).polar (liftChart (I := TowerIndex m) (i, false) etaS) p) =
      coverCurve γ P.1.k (cyl (zetaS (zetaS.symm (expPolar (-p))))).2 := congrArg (B₀).u (polar_eta (I := TowerIndex m) (i, false) p)
    rw [h1, zetaS_symm_apply,
      per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _), coverCurve, Prod.snd_neg,
      show (P.1.k : ℝ) * -p.2 = -1 * P.1.k * p.2 by ring, sub_self]

theorem tower_orbit {x : (towerSurface m).S} (hx : x ∈ (B₀).punct) : (B₀).orbit x = some P :=
  if_pos ((tower_punct P γ q₀ m x).1 hx)

variable {P γ}

/-- **There is a matching angle at every interface pair.** -/
theorem tower_exists_angle [T2Space Q] (hγ : γ ∈ P.1.reps) {z z' : (towerSurface m).S} (h : (B₀).IsIface z z') :
    ∃ A, (towerSurface m).IsAngle z z' A ∧
      ∀ v ∈ A, ∃ q, (towerSurface m).IsDirLimit (B₀).u z v.1 q ∧ (towerSurface m).IsDirLimit (B₀).u z' v.2 q := by
  obtain ⟨i, rfl, rfl⟩ := (tower_iface P γ q₀ m z z').1 h
  have hc : ∀ z ∈ (B₀).punct, ∀ᶠ y in 𝓝[≠] z, ContinuousAt (B₀).a y ∧ ContinuousAt (B₀).u y := fun z _ => by
    have h1 : ((B₀).punct \ {z})ᶜ ∈ 𝓝 z := ((tower_finite_punct P γ q₀ m).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyz
    have h2 := tower_smooth P γ q₀ m (x := y) fun hp => hy ⟨hp, hyz⟩
    exact ⟨h2.1.continuousAt, h2.2.1.continuousAt⟩
  have h1 := hc (cp i.castSucc zeroS) ((tower_punct P γ q₀ m _).2 ⟨_, Or.inl rfl⟩)
  have h2 := hc (cp i.succ inftyS) ((tower_punct P γ q₀ m _).2 ⟨_, Or.inr rfl⟩)
  have hp : (1 : ℝ) < 2 * Real.pi := by have := Real.pi_gt_three; linarith
  obtain ⟨φ, hφ, c, γ₁, hγ₁, h3⟩ := (tower_end_pos P γ q₀ m hγ 3 1 i.castSucc).exists_rep (Or.inl rfl) zero_le_one
    (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2)
  obtain ⟨φ', hφ', c', γ₂, hγ₂, h4⟩ := (tower_end_neg P γ q₀ m hγ 3 1 i.succ).exists_rep (Or.inr rfl) zero_le_one
    (h2.mono fun _ h => h.1) (h2.mono fun _ h => h.2)
  exact NodedSurface.exists_matching_angle le_rfl hp hp hφ hφ' hγ₁ hγ₂ h3 h4

/-- **The data**, with a matching angle at every interface pair. -/
def towerData [T2Space Q] (hγ : γ ∈ P.1.reps) : BuildingData H (towerSurface m) :=
  { towerData₀ P γ q₀ m with
    angle := fun z z' => open Classical in if h : (B₀).IsIface z z' then (tower_exists_angle q₀ m hγ h).choose else ∅ }

variable [T2Space Q] (hγ : γ ∈ P.1.reps)

local notation "B" => towerData q₀ m hγ

theorem isTrivialCyl_tower (i : Fin (m + 1)) (p : S2) : (B).IsTrivialCyl (cp i p) :=
  isTrivialCyl_sphere (N := towerNodes m) (W := B) hγ (i := (i, false)) ((tower_posAll P γ q₀ m).symm.subset ⟨i, rfl⟩)
    ((tower_negAll P γ q₀ m).symm.subset ⟨i, rfl⟩) (tower_special_false P γ q₀ m i)
    (tower_orbit P γ q₀ m ((tower_punct P γ q₀ m _).2 ⟨i, Or.inl rfl⟩))
    (tower_orbit P γ q₀ m ((tower_punct P γ q₀ m _).2 ⟨i, Or.inr rfl⟩)) (fun _ => rfl) p

theorem not_isTrivialCyl_tower (i : Fin (m + 1)) (p : S2) : ¬ (B).IsTrivialCyl (dp i p) := by
  rintro ⟨-, z, hz, z', -, -, h, -⟩
  have h1 : z ∈ connectedComponent (α := (towerSurface m).S) (dp i p) := (h.symm.subset (mem_insert z {z'})).2
  have hC : connectedComponent (α := (towerSurface m).S) (dp i p) = range (dp i) := component_sp (I := TowerIndex m) (i, true) p
  rw [hC] at h1
  obtain ⟨q, rfl⟩ := h1
  obtain ⟨j, hj⟩ := (tower_posAll P γ q₀ m).subset hz
  exact cp_ne_dp hj.symm

theorem not_isUnstable_tower (i : Fin (m + 1)) (p : S2) : ¬ (B).IsUnstable (dp i p) := by
  have hne : zeroS ≠ zetaS.symm 1 := fun h => by
    have := congrArg zetaS h; rw [zetaS_zeroS, zetaS_symm_apply] at this; exact zero_ne_one this
  have hne' : inftyS ≠ zetaS.symm 1 := fun h => mem_zetaS_source.1 (zetaS.map_target (mem_univ (1 : ℂ))) h.symm
  have hs := tower_special_true P γ q₀ m i p
  have hfin : ((B₀).special ∩ connectedComponent (α := (towerSurface m).S) (dp i p)).Finite := by
    refine Finite.subset ((tower_finite_punct P γ q₀ m).union (s := (B₀).punct) (t := (B₀).mark) ?_) fun x hx =>
      (tower_special P γ q₀ m x).1 hx.1
    refine (finite_iUnion fun i : Fin (m + 1) => (Set.toFinite ({zeroS, inftyS, zetaS.symm 1} : Set S2)).image (dp i)).subset ?_
    rintro x ⟨i, q, hq, rfl⟩
    exact mem_iUnion.2 ⟨i, q, hq, rfl⟩
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · have h1 := (ncard_le_ncard hs hfin).trans h
    have hinj : Injective (dp i : S2 → (spheres (TowerIndex m)).S) := (isOpenEmbedding_sp (I := TowerIndex m) (i, true)).injective
    have h3 : (dp i '' ({zeroS, inftyS, zetaS.symm 1} : Set S2)).ncard = _ := ncard_image_of_injective _ hinj
    rw [h3,
      ncard_eq_three.2 ⟨_, _, _, zeroS_ne_inftyS, hne, hne', rfl⟩] at h1
    omega
  · exact ((image_nonempty.2 ⟨zeroS, Or.inl rfl⟩).mono hs).ne_empty h

/-- **Trivial cylinders over `P` on the floors `0, …, m`, together with constant spheres with three marked points, form a stable building**
of height `m + 1`, for every periodic orbit `P` of every stable Hamiltonian structure. -/
theorem isBuilding_tower {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : (B).IsBuilding k δ := by
  have hpu : ∀ x, x ∈ (B).punct ↔ ∃ i, x = cp i zeroS ∨ x = cp i inftyS := tower_punct P γ q₀ m
  have hmark : ∀ z, z ∈ (B).mark → z ∉ (B).punct := by
    rintro _ ⟨i, p, -, rfl⟩ h
    obtain ⟨j, h | h⟩ := (hpu _).1 h
    exacts [cp_ne_dp h.symm, cp_ne_dp h.symm]
  constructor
  case finite_neg => exact finite_singleton _
  case finite_mark =>
    refine (finite_iUnion fun i : Fin (m + 1) => (Set.toFinite ({zeroS, inftyS, zetaS.symm 1} : Set S2)).image (dp i)).subset ?_
    rintro x ⟨i, q, hq, rfl⟩
    exact mem_iUnion.2 ⟨i, q, hq, rfl⟩
  case finite_pos => exact finite_singleton _
  case neg_mark => exact disjoint_left.2 fun z hz hz' => hmark z hz' (Or.inr (Or.inl hz))
  case neg_pos => exact disjoint_left.2 fun z hz hz' => zeroS_ne_inftyS (cp_inj.1 (Eq.trans (Eq.symm hz') hz)).2
  case mark_pos => exact disjoint_left.2 fun z hz hz' => hmark z hz (Or.inl (Or.inl hz'))
  case free_nodal =>
    refine disjoint_left.2 ?_
    rintro z ((hz | hz) | hz) ⟨p, ⟨i, rfl⟩, h⟩
    · rcases Sym2.mem_iff.1 h with h | h
      · exact zeroS_ne_inftyS (cp_inj.1 (Eq.trans (Eq.symm h) hz)).2
      · exact Fin.succ_ne_zero _ (cp_inj.1 (Eq.trans (Eq.symm h) hz)).1
    · exact hmark z hz (tower_nodalPts P γ q₀ m ⟨_, ⟨i, rfl⟩, h⟩)
    · rcases Sym2.mem_iff.1 h with h | h
      · exact (Fin.castSucc_lt_last i).ne (cp_inj.1 (Eq.trans (Eq.symm h) hz)).1
      · exact zeroS_ne_inftyS (cp_inj.1 (Eq.trans (Eq.symm h) hz)).2.symm
  case floor_const =>
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have h1 : ∀ y ∈ connectedComponent x, (B).floor y = (B).floor x := fun y hy => by
      obtain ⟨i, p, rfl⟩ := sp_surj (I := TowerIndex m) x
      have hC : connectedComponent (α := (towerSurface m).S) (sp i p) = range (sp i) := component_sp i p
      rw [hC] at hy
      obtain ⟨q, rfl⟩ := hy; rfl
    exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) h1
  case floor_le => exact fun x => Nat.lt_succ_iff.1 x.1.1.2
  case floor_node =>
    rintro x y ⟨i, hi⟩
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ((tower_iface P γ q₀ m _ _).2 ⟨i, rfl, rfl⟩))
    · exact Or.inr (Or.inr ((tower_iface P γ q₀ m _ _).2 ⟨i, rfl, rfl⟩))
  case floor_neg => rintro x rfl; rfl
  case floor_pos => rintro x rfl; rfl
  case orbit_none =>
    intro x
    by_cases h : ∃ i, x = cp i zeroS ∨ x = cp i inftyS
    · have h1 : (B).orbit x = some P := if_pos h
      rw [h1]
      exact ⟨fun h2 => absurd h2 (by simp), fun h2 => absurd ((hpu x).2 h) h2⟩
    · have h1 : (B).orbit x = none := if_neg h
      exact ⟨fun _ h2 => h ((hpu x).1 h2), fun _ => h1⟩
  case orbit_iface =>
    intro z z' h
    obtain ⟨i, rfl, rfl⟩ := (tower_iface P γ q₀ m _ _).1 h
    exact (tower_orbit P γ q₀ m ((hpu _).2 ⟨_, Or.inl rfl⟩)).trans (tower_orbit P γ q₀ m ((hpu _).2 ⟨_, Or.inr rfl⟩)).symm
  case continuousOn_a => exact fun x hx => (tower_smooth P γ q₀ m hx).1.continuousAt.continuousWithinAt
  case continuousOn_u => exact fun x hx => (tower_smooth P γ q₀ m hx).2.1.continuousAt.continuousWithinAt
  case regular =>
    intro x hx _
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ (B₀).punct := (tower_finite_punct P γ q₀ m).isClosed.isOpen_compl.mem_nhds hx
    exact ⟨isHlocNear_of_contMDiffAt hk (h1.mono fun y hy => (tower_smooth P γ q₀ m hy).1),
      isHlocNear_of_contMDiffAt hk (h1.mono fun y hy => (tower_smooth P γ q₀ m hy).2.1)⟩
  case nodal =>
    rintro x y ⟨⟨i, hi⟩, h2⟩
    have h2' : (B₀).floor x = (B₀).floor y := h2
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h3 : (i.castSucc : ℕ) = (i.succ : ℕ) := h2'
      simp at h3
    · have h3 : (i.succ : ℕ) = (i.castSucc : ℕ) := h2'
      simp at h3
  case end_pos =>
    intro z hz P' hP'
    obtain ⟨i, rfl⟩ := (tower_posAll P γ q₀ m).subset hz
    obtain rfl : P = P' := Option.some.inj ((tower_orbit P γ q₀ m ((hpu _).2 ⟨i, Or.inl rfl⟩)).symm.trans hP')
    exact tower_end_pos P γ q₀ m hγ k _ i
  case end_neg =>
    intro z hz P' hP'
    obtain ⟨i, rfl⟩ := (tower_negAll P γ q₀ m).subset hz
    obtain rfl : P = P' := Option.some.inj ((tower_orbit P γ q₀ m ((hpu _).2 ⟨i, Or.inr rfl⟩)).symm.trans hP')
    exact tower_end_neg P γ q₀ m hγ k _ i
  case angle_iface =>
    intro z z' h
    have h1 : (B).angle z z' = (tower_exists_angle q₀ m hγ h).choose := dif_pos h
    rw [h1]
    exact (tower_exists_angle q₀ m hγ h).choose_spec.1
  case angle_empty => exact fun z z' h => dif_neg h
  case angle_match =>
    intro z z' v hv
    by_cases h : (B₀).IsIface z z'
    · have h1 : (B).angle z z' = (tower_exists_angle q₀ m hγ h).choose := dif_pos h
      rw [h1] at hv
      exact (tower_exists_angle q₀ m hγ h).choose_spec.2 v hv
    · have h1 : (B).angle z z' = ∅ := dif_neg h
      rw [h1] at hv
      exact absurd hv (notMem_empty v)
  case area_nonneg => exact fun x => (tower_area P γ q₀ m x).ge
  case stable =>
    intro x h1 h2
    obtain ⟨i, p, rfl | rfl⟩ := tower_surj x
    · exact absurd (isTrivialCyl_tower q₀ m hγ i p) h1
    · exact absurd h2 (not_isUnstable_tower q₀ m hγ i p)
  case nontrivial =>
    exact fun i hi => ⟨dp ⟨i, Nat.lt_succ_of_le hi⟩ zeroS, rfl, not_isTrivialCyl_tower q₀ m hγ _ zeroS⟩

/-- The building of `isBuilding_tower`. -/
def towerBuilding {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : Building H k δ :=
  ⟨towerSurface m, towerData q₀ m hγ, isBuilding_tower q₀ m hγ hk δ⟩

end Data

open Ellipsoid in
/-- **A building of height two over a closed manifold with a non-degenerate structure**: on `S³`, with the structure of an ellipsoid with
irrational `b`, there is a stable building of height two with exactly one interface pair, at which the orbit has covering number `2`. -/
theorem exists_building_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    CompactSpace S3 ∧ (ellSH hb).IsNondegenerate ∧ ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ)
      (P : orbits (ellSH hb)) (z z' : α.dom.S), P.1.k = 2 ∧ α.data.top = 1 ∧ α.data.orbit z = some P ∧ α.data.orbit z' = some P ∧
        (∀ x y, α.data.IsIface x y ↔ x = z ∧ y = z') ∧ (α.data.angle z z').Nonempty := by
  have hn := isNondegenerate_ell hb hirr
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hn
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  have hi : ∀ x y, (towerData₀ P γ (γ.1 0) 1).IsIface x y ↔ x = cp 0 zeroS ∧ y = cp 1 inftyS := fun x y => by
    refine (tower_iface P γ (γ.1 0) 1 x y).trans ⟨?_, fun h => ⟨0, h⟩⟩
    rintro ⟨i, h⟩
    obtain rfl := Subsingleton.elim i 0
    exact h
  refine ⟨inferInstance, hn, δ, towerBuilding (γ.1 0) 1 hγ le_rfl _, P, cp 0 zeroS, cp 1 inftyS, rfl, rfl,
    tower_orbit P γ (γ.1 0) 1 ((tower_punct P γ (γ.1 0) 1 _).2 ⟨0, Or.inl rfl⟩), tower_orbit P γ (γ.1 0) 1 ((tower_punct P γ (γ.1 0) 1 _).2 ⟨1, Or.inr rfl⟩), hi, ?_⟩
  obtain ⟨v, w, -, -, hA⟩ := (isBuilding_tower (γ.1 0) 1 hγ le_rfl (δ.δ 0).δ).angle_iface _ _ ((hi _ _).2 ⟨rfl, rfl⟩)
  have h1 : (v, w) ∈ (towerSurface 1).angleClass (cp 0 zeroS) (cp 1 inftyS) v w :=
    ⟨1, 1, one_pos, one_pos, 0, by simp [NodedSurface.rot]⟩
  exact ⟨(v, w), hA.symm.subset h1⟩

end SFT
