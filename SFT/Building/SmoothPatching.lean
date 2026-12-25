import SFT.Building.CoreEstimate
import SFT.Building.NeckVariables
import SFT.Building.MapSuperposition

/-!
# Sc-smoothness of a section on a surface with necks, by patching

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.7 and §2.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

A map `f` from a domain of an sc-Banach space into the forms on a noded surface is sc-smooth if near every parameter `p₀` and every point `y` of the surface it has the values of some sc-smooth map.  The local maps come from smooth coefficients on the core, from the Cauchy–Riemann expression at an end which is not glued,
and from an sc-smooth map into the pair space on a neck.

* `IsSmoothNear`: the local condition; **`isScSmooth_of_isSmoothNear`**: the patching theorem.
* `IsSmoothNear.of_op`: the values are those of `I(x(p))`, `I` an sc-operator, `x` sc-smooth.
* `IsSmoothNear.of_levels`, **`IsSmoothNear.of_coef`**, **`IsSmoothNear.of_end`**: families which are smooth on every level, smooth coefficients at a point without weight, a free end.
* **`IsSmoothNear.of_neck`**: the reading on a neck is an sc-smooth map into the pair space for `s ≥ s₂`.
* **`NeckSystem.isScSmooth_of_necks`**: the whole surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

noncomputable section

namespace SFT

open EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {G : ScBanach} {U : Set (G 0)} {f : G 0 → (B.sp ℓ hℓ) 0} {p₀ : G 0} {y : X.S}

/-! ## 1. The patching theorem -/

/-- **Near `(p₀, y)` the map `f` has the values of an sc-smooth map**: there are open sets `O ∋ p₀`, `V ∋ y` and `g`, sc-smooth on `U ∩ O`, such that the forms `f(p)` and `g(p)` are equal at the points of `V` for `p ∈ U ∩ O`. The points of `W` need no condition, since there all forms are `0`. -/
def IsSmoothNear (B : W.EndBundle F) (hℓ : 2 ≤ ℓ) (U : Set (G 0)) (f : G 0 → (B.sp ℓ hℓ) 0) (p₀ : G 0) (y : X.S) : Prop :=
  ∃ O : Set (G 0), IsOpen O ∧ p₀ ∈ O ∧ ∃ V : Set X.S, IsOpen V ∧ y ∈ V ∧ ∃ g : G 0 → (B.sp ℓ hℓ) 0, IsScSmooth (U ∩ O) g ∧ ∀ p ∈ U ∩ O, ∀ z ∈ V, z ∉ W.pts → B.ev hℓ 0 z (f p) = B.ev hℓ 0 z (g p)

/-- An sc-smooth map is sc-smooth near every point. -/
theorem _root_.Polyfold.IsScSmooth.smoothNear (h : IsScSmooth U f) (p₀ : G 0) (y : X.S) : IsSmoothNear B hℓ U f p₀ y :=
  ⟨univ, isOpen_univ, mem_univ _, univ, isOpen_univ, mem_univ _, f, by rwa [inter_univ], fun _ _ _ _ _ => rfl⟩

/-- **Patching**: `f` is sc-smooth on `U` if it is so near every parameter `p₀ ∈ U` and every point of the surface. -/
theorem isScSmooth_of_isSmoothNear (hU : IsScDomain G U) (h : ∀ p₀ ∈ U, ∀ y, IsSmoothNear B hℓ U f p₀ y) : IsScSmooth U f := by
  classical
  refine IsScSmooth.of_locally hU fun p₀ hp₀ => ?_
  choose O hO hpO V hV hy g hg he using h p₀ hp₀
  obtain ⟨ι, _, a, χ, hχ⟩ := exists_patch W hV hy
  choose μ hμ using fun i => exists_fnForm (B := B) (hχ.smooth i) hℓ
  have hO' : IsOpen (⋂ i, O (a i)) := isOpen_iInter_of_finite fun i => hO (a i)
  have hD := hU.inter_isOpen hO'
  refine ⟨⋂ i, O (a i), hO', mem_iInter.2 fun i => hpO (a i), ?_⟩
  have hsub : ∀ i, U ∩ ⋂ i, O (a i) ⊆ U ∩ O (a i) := fun i p hp => ⟨hp.1, mem_iInter.1 hp.2 i⟩
  have h1 : IsScSmooth (U ∩ ⋂ i, O (a i)) fun p => ∑ i, μ i 0 (g (a i) p) := isScSmooth_finsetSum hD _ fun i _ =>
    IsScSmooth.comp hD (isScDomain_univ _) ((μ i).isScSmooth (isScDomain_univ _)) ((hg (a i)).of_subset hD (hsub i)) (mapsTo_univ _ _)
  refine h1.congr hD fun p hp => EndBundle.ev_inj (B := B) fun z => ?_
  by_cases hzW : z ∈ W.pts
  · exact (ev_of_pt hzW).trans (ev_of_pt hzW).symm
  rw [map_sum]
  have h2 : ∀ i, B.ev hℓ 0 z (μ i 0 (g (a i) p)) = χ i z • B.ev hℓ 0 z (f p) := fun i => by
    rw [hμ]
    by_cases hz : z ∈ V (a i)
    · rw [he (a i) p ⟨hp.1, mem_iInter.1 hp.2 i⟩ z hz hzW]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hχ.sub i h), zero_smul, zero_smul]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_smul, hχ.sum, one_smul]

/-- **The local map from an sc-operator into the forms**: near `(p₀, y)` the form `f(p)` has the values of `I(x(p))`, where `x` is sc-smooth with values in another sc-Banach space `Y`, for example a pair space, and `I : Y → forms` is an sc-operator. -/
theorem IsSmoothNear.of_op (hU : IsScDomain G U) {Y : ScBanach} (I : ScOperator Y (B.sp ℓ hℓ)) {O : Set (G 0)} (hO : IsOpen O) (hp₀ : p₀ ∈ O) {x : G 0 → Y 0} (hx : IsScSmooth (U ∩ O) x) {V : Set X.S} (hV : IsOpen V) (hy : y ∈ V)
    (e : ∀ p ∈ U ∩ O, ∀ z ∈ V, z ∉ W.pts → B.ev hℓ 0 z (f p) = B.ev hℓ 0 z (I 0 (x p))) : IsSmoothNear B hℓ U f p₀ y :=
  ⟨O, hO, hp₀, V, hV, hy, fun p => I 0 (x p), IsScSmooth.comp (hU.inter_isOpen hO) (isScDomain_univ _) (I.isScSmooth (isScDomain_univ _)) hx (mapsTo_univ _ _), e⟩

/-! ## 2. The local maps on the core -/

section Core

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma continuousOn_pair {Y : ScBanach} {a : G 0 → P × Y 0} (ha : IsScSmooth (E := G) (F := (ScBanach.const P).prod Y) U a) : ContinuousOn (fun p => (a p).1) U ∧ ContinuousOn (fun p => (a p).2) U := by
  have h : ContinuousOn a U := ha.isSc1.isSc0.continuousOn_base
  exact ⟨continuous_fst.comp_continuousOn h, continuous_snd.comp_continuousOn h⟩

lemma exists_norm_lt {A B V : Type*} [TopologicalSpace A] [TopologicalSpace B] [NormedAddCommGroup V] {g : A × B → V} (hg : Continuous g) {v₀ : A} {y : B} {c : ℝ} (hu : ‖g (v₀, y)‖ < c) :
    ∃ O : Set A, IsOpen O ∧ v₀ ∈ O ∧ ∃ V : Set B, IsOpen V ∧ y ∈ V ∧ ∀ v ∈ O, ∀ z ∈ V, ‖g (v, z)‖ < c := by
  obtain ⟨O, V, hO, hV, h2, h3, h4⟩ := isOpen_prod_iff.1 (isOpen_lt hg.norm continuous_const) v₀ y hu
  exact ⟨O, hO, h2, V, hV, h3, fun v hv z hz => h4 (mk_mem_prod hv hz)⟩

/-- The values of maps near `v₀` at points near `y` are small if the value of `v₀` at `y` is. -/
lemma exists_ev_lt {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {k : ℕ} (hk : 2 ≤ k) {v₀ : (W.sp F' k hk) 0} {c : ℝ} (hu : ‖W.ev F' hk 0 y v₀‖ < c) :
    ∃ O : Set ((W.sp F' k hk) 0), IsOpen O ∧ v₀ ∈ O ∧ ∃ V : Set X.S, IsOpen V ∧ y ∈ V ∧ ∀ v ∈ O, ∀ z ∈ V, ‖W.ev F' hk 0 z v‖ < c :=
  exists_norm_lt (W.continuous_ev_prod F' hk) hu


/-- The composition of a family which is smooth on every level with sc-smooth parameters `θ(p)` and an sc-smooth argument `u(p)`. -/
theorem IsSmoothNear.of_levels (hU : IsScDomain G U) (hp₀ : p₀ ∈ U) {Y : ScBanach} {O : Set P} (hO : IsOpen O) {N : ∀ m, P × Y m → (B.sp ℓ hℓ) m} (hN : SmoothLevels Y (B.sp ℓ hℓ) O N) {a : G 0 → P × Y 0} (ha : IsScSmooth (E := G) (F := (ScBanach.const P).prod Y) U a)
    (h0 : (a p₀).1 ∈ O) {O₁ : Set (G 0)} (hO₁ : IsOpen O₁) (hpO₁ : p₀ ∈ O₁) {V : Set X.S} (hV : IsOpen V) (hy : y ∈ V) (e : ∀ p ∈ U ∩ O₁, (a p).1 ∈ O → ∀ z ∈ V, z ∉ W.pts → B.ev hℓ 0 z (f p) = B.ev hℓ 0 z (N 0 (a p))) : IsSmoothNear B hℓ U f p₀ y := by
  have hc : ContinuousOn (fun p => (a p).1) U := (continuousOn_pair ha).1
  obtain ⟨O₂, hO₂, hO₂'⟩ := (_root_.continuousOn_iff'.1 hc) O hO
  have hm : ∀ p ∈ U, p ∈ O₂ ↔ (a p).1 ∈ O := fun p hp => ⟨fun h => (hO₂'.symm.subset ⟨h, hp⟩).1, fun h => (hO₂'.subset ⟨h, hp⟩).1⟩
  have hD := hU.inter_isOpen (hO₁.inter hO₂)
  refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, ⟨hpO₁, (hm p₀ hp₀).2 h0⟩, V, hV, hy, fun p => N 0 (a p), ?_, fun p hp z hz hzW => e p ⟨hp.1, hp.2.1⟩ ((hm p hp.1).1 hp.2.2) z hz hzW⟩
  exact IsScSmooth.comp hD (isScDomain_open (X := (ScBanach.const P).prod Y) (hO.prod isOpen_univ)) (hN.isScSmooth hO) (ha.of_subset hD inter_subset_left) fun p hp => ⟨(hm p hp.1).1 hp.2.2, mem_univ _⟩

/-- **Smooth coefficients at a point `y` without weight**: near `(p₀, y)` the form `f(p)` is `g(θ(p), z, u(p)(z), Du(p)(z))`, where `θ` and `u` are sc-smooth, and `g` has values in the forms of type `(0,1)` and is smooth for `θ ∈ O`, `|u| < r`; the value `u(p₀)(y)` is less than `r/2`. -/
theorem IsSmoothNear.of_coef (hU : IsScDomain G U) (hp₀ : p₀ ∈ U) (hyW : y ∉ W.pts) {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {θ : G 0 → P} {u : G 0 → (W.sp F' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) 0}
    (ha : IsScSmooth (E := G) (F := (ScBanach.const P).prod (W.sp F' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) U fun p => (θ p, u p)) {O : Set P} (hO : IsOpen O) (h0 : θ p₀ ∈ O) {r : ℝ} (hr : 0 < r) (hu : ‖W.ev F' (hℓ.trans (Nat.le_succ ℓ)) 0 y (u p₀)‖ < r / 2)
    {g : P → X.S → F' → (E2 →L[ℝ] F') → E2 →L[ℝ] F} (hg : IsSmoothCoef W O (ball 0 r) g) (hJ : ∀ q ∈ O, ∀ z ∉ W.pts, ∀ x ∈ ball (0 : F') r, ∀ D v, g q z x D (X.j.J z v) = -B.K z (g q z x D v)) {O₁ : Set (G 0)} (hO₁ : IsOpen O₁) (hpO₁ : p₀ ∈ O₁) {V : Set X.S} (hV : IsOpen V) (hy : y ∈ V)
    (e : ∀ p ∈ U ∩ O₁, ∀ z ∈ V, z ∉ W.pts → B.ev hℓ 0 z (f p) = g (θ p) z (W.ev F' (hℓ.trans (Nat.le_succ ℓ)) 0 z (u p)) (X.d (fun z => W.ev F' (hℓ.trans (Nat.le_succ ℓ)) 0 z (u p)) z)) : IsSmoothNear B hℓ U f p₀ y := by
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  have hV' : V ∩ W.ptsᶜ ∈ 𝓝 y := (hV.inter W.finite_pts.isClosed.isOpen_compl).mem_nhds ⟨hy, hyW⟩
  obtain ⟨κ, -, hκ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y).mem_iff.1 hV'
  obtain ⟨N, hN, hNv⟩ := exists_coreSmooth_local B hℓ κ.contMDiff (Set.disjoint_left.2 fun z hz => (hκ hz).2) hO hr hg hJ
  -- the values are small near `(p₀, y)`
  have hc : ContinuousOn u U := (continuousOn_pair ha).2
  obtain ⟨O₂, hO₂o, hO₂p, V₂, hV₂o, hV₂y, h2⟩ := exists_ev_lt hℓ' hu
  obtain ⟨O₃, hO₃, hO₃'⟩ := (_root_.continuousOn_iff'.1 hc) O₂ hO₂o
  obtain ⟨V₁, hV₁, hV₁o, hV₁y⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (hV₂o.mem_nhds hV₂y) κ.eventuallyEq_one)
  refine IsSmoothNear.of_levels hU hp₀ hO hN ha h0 (hO₁.inter hO₃) ⟨hpO₁, (hO₃'.subset ⟨hO₂p, hp₀⟩).1⟩ hV₁o hV₁y fun p hp hθ z hz hzW => ?_
  have h3 : κ z = 1 := (hV₁ hz).2
  have h4 : z ∈ V := (hκ (subset_tsupport _ (by rw [mem_support, h3]; exact one_ne_zero))).1
  have h5 : u p ∈ O₂ := (hO₃'.symm.subset ⟨hp.2.2, hp.1⟩).1
  rw [e p ⟨hp.1, hp.2.1⟩ z h4 hzW]
  refine Eq.trans ?_ (hNv 0 (θ p) hθ (u p) z hzW (h2 _ h5 z (hV₁ hz).1).le).symm
  rw [h3, one_smul]

/-- **An end which is not glued** (class `2`): in the polar coordinates at `y ∈ W.pts`, for `s ≥ s₁`, the form `f(p)` has the value `L 𝒟₀(θ(p), u(p))(s, t)` on `∂_s`, where `𝒟₀` is the Cauchy–Riemann expression with the smooth coefficients `D`, and `θ`, `u` are sc-smooth. -/
theorem IsSmoothNear.of_end {f : G 0 → (B.sp 2 le_rfl) 0} (hU : IsScDomain G U) (hp₀ : p₀ ∈ U) (hy : y ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : W.IsDisk φ y) {ι : Type} [Fintype ι] (D : SFT.Orbit.CRData P ι) (L : SFT.Orbit.Tgt ι →L[ℝ] F)
    {a : G 0 → P × (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2)) 0} (ha : IsScSmooth (E := G) (F := (ScBanach.const P).prod (W.sp (SFT.Orbit.Tgt ι) 3 (Nat.le_succ 2))) U a) {O₁ : Set (G 0)} (hO₁ : IsOpen O₁) (hpO₁ : p₀ ∈ O₁) {s₁ : ℝ}
    (e : ∀ p ∈ U ∩ O₁, ∀ q : ℝ × ℝ, 0 ≤ q.1 → s₁ ≤ q.1 → B.ev le_rfl 0 (X.polar φ q) (f p) = B.antiForm φ (X.polar φ q) (L (punctExpr W (Nat.le_succ 2) φ y 1 D (a p).1 (a p).2 q))) : IsSmoothNear B le_rfl U f p₀ y := by
  obtain ⟨N, hN, hNv⟩ := exists_endForm B hφ hy (isCut_neckCut hy) D L
  have h1 : φ ⁻¹' ball 0 (min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁))) ∈ 𝓝 y :=
    (φ.continuousAt hφ.hol.1).preimage_mem_nhds (by rw [hφ.hol.2.1]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨V, hV, hVo, hyV⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem h1 (φ.open_source.mem_nhds hφ.hol.1))
  refine IsSmoothNear.of_levels hU hp₀ isOpen_univ hN ha (mem_univ _) hO₁ hpO₁ hVo hyV fun p hp _ z hz hzW => ?_
  obtain ⟨hz1, hz2⟩ := hV hz
  have hz3 : ‖φ z‖ < min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁)) := mem_ball_zero_iff.1 hz1
  obtain ⟨q, hq, rfl⟩ := hφ.exists_polar (y := z) ⟨φ z, mem_closedBall_zero_iff.2 ((hz3.le.trans (min_le_left _ _)).trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))), φ.left_inv hz2⟩ fun h => hzW (h ▸ hy)
  rw [hφ.apply_polar hq] at hz3
  have hq1 : s₁ ≤ q.1 := by
    have h2 := hz3.trans_le (min_le_right _ _)
    rw [GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
    nlinarith [Real.pi_pos]
  rw [e p hp q hq hq1]
  refine Eq.trans ?_ ((hNv 0 (a p).1 (a p).2).1 q hq).symm
  rw [neckCut_eq_one (hz3.le.trans (min_le_left _ _)), one_smul]

end Core

/-! ## 3. The necks -/

namespace NeckSystem

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι) {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))

/-- **The points of the neck `n` with `s > s₂`**, and the two points of `W`. -/
def tail (n : 𝒩) (s₂ : ℝ) : Set X.S := {y | ∃ b, y ∈ ((𝒮.𝓔 n).φ b).source ∧ ‖(𝒮.𝓔 n).φ b y‖ < min (Real.exp (-2 * Real.pi * s₂)) 1}

omit [Fintype 𝒩] in
lemma isOpen_tail (n : 𝒩) (s₂ : ℝ) : IsOpen (𝒮.tail n s₂) := by
  have e : 𝒮.tail n s₂ = ⋃ b, ((𝒮.𝓔 n).φ b).source ∩ (𝒮.𝓔 n).φ b ⁻¹' ball 0 (min (Real.exp (-2 * Real.pi * s₂)) 1) := Set.ext fun y => by simp [tail]
  rw [e]
  exact isOpen_iUnion fun b => ((𝒮.𝓔 n).φ b).isOpen_inter_preimage isOpen_ball

omit [Fintype 𝒩] in
lemma x_mem_tail (n : 𝒩) (s₂ : ℝ) (b : Bool) : (𝒮.𝓔 n).x b ∈ 𝒮.tail n s₂ := by
  refine ⟨b, ((𝒮.𝓔 n).disk b).hol.1, ?_⟩
  rw [((𝒮.𝓔 n).disk b).hol.2.1, norm_zero]
  positivity

omit [Fintype 𝒩] in
/-- The points of the tail have polar coordinates with `s > s₂`. -/
lemma exists_polar_of_tail {n : 𝒩} {s₂ : ℝ} {y : X.S} (hy : y ∈ 𝒮.tail n s₂) (hyW : y ∉ W.pts) : ∃ b, ∃ q : ℝ × ℝ, 0 < q.1 ∧ s₂ < q.1 ∧ y = X.polar ((𝒮.𝓔 n).φ b) q := by
  obtain ⟨b, h1, h2⟩ := hy
  have hd := (𝒮.𝓔 n).disk b
  obtain ⟨q, hq, rfl⟩ := hd.exists_polar (y := y) ⟨(𝒮.𝓔 n).φ b y, mem_closedBall_zero_iff.2 (h2.le.trans (min_le_right _ _)), ((𝒮.𝓔 n).φ b).left_inv h1⟩ fun h => hyW (h ▸ (𝒮.𝓔 n).mem b)
  rw [hd.apply_polar hq, GWMemoir.norm_expPolar, lt_min_iff, Real.exp_lt_exp, Real.exp_lt_one_iff] at h2
  exact ⟨b, q, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], rfl⟩

/-- **The reading of `f` on the neck `n` near `p₀`**: there are `O ∋ p₀`, `s₂`, and a map `x` into the pair space, sc-smooth on `U ∩ O`, such that `ρ'_n f(p)` and `x(p)` have equal values for `s ≥ s₂`. -/
def SmoothOnNeck (U : Set (G 0)) (f : G 0 → (B.sp ℓ hℓ) 0) (s₂ : ℝ) (n : 𝒩) (p₀ : G 0) : Prop :=
  ∃ O : Set (G 0), IsOpen O ∧ p₀ ∈ O ∧ ∃ x : G 0 → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0, IsScSmooth (U ∩ O) x ∧
    ∀ p ∈ U ∩ O, ∀ (hk : 2 ≤ ℓ + 0) u v, IsRep hk ((M n).ρ' 0 (f p)) u → IsRep hk (x p) v → ∀ b (q : ℝ × ℝ), s₂ ≤ q.1 → u b q = v b q

/-- **The reading on a neck gives the local condition** at the points of the neck with `s > s₂`, if `s₂ ≥ s₀ + 2`. -/
theorem SmoothOnNeck.smoothNear {𝒮 : NeckSystem B A 𝒩 ι} {M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)} (hU : IsScDomain G U) {s₂ : ℝ} {n : 𝒩} (hs : (𝒮.𝒯 n).s₀ + 2 ≤ s₂) (h : 𝒮.SmoothOnNeck M U f s₂ n p₀) (hy : y ∈ 𝒮.tail n s₂) : IsSmoothNear B hℓ U f p₀ y := by
  obtain ⟨O, hO, hp₀, x, hx, he⟩ := h
  have hD := hU.inter_isOpen hO
  refine ⟨O, hO, hp₀, 𝒮.tail n s₂, 𝒮.isOpen_tail n s₂, hy, fun p => (M n).η' 0 (x p), IsScSmooth.comp hD (isScDomain_univ _) (((M n).η').isScSmooth (isScDomain_univ _)) hx (mapsTo_univ _ _), fun p hp z hz hzW => ?_⟩
  obtain ⟨b, q, hq, hq', rfl⟩ := 𝒮.exists_polar_of_tail hz hzW
  have hk : 2 ≤ ℓ + 0 := hℓ
  obtain ⟨v, hv⟩ := exists_isRep_one hk (x p)
  obtain ⟨u, hu, hu'⟩ := (M n).ρ'_spec 0 hk (f p)
  refine 𝒮.form_eq_at n b hq ?_
  have h1 : (𝒮.𝒯 n).κ q.1 = 1 := (𝒮.𝒯 n).κ_one (hs.trans hq'.le)
  have h2 : ((𝒮.𝒯 n).T b).s₀ < q.1 := ((𝒮.𝒯 n).le_s₀ b).trans_lt (by linarith)
  rw [((M n).η'_spec 0 hk (x p) v hv).1 b q hq, ← he p hp hk u v hu hv b q hq'.le, hu' b q hq, h1, mul_one, map_smul, smul_smul, sgn_mul_sgn, one_smul, ((𝒮.𝒯 n).T b).L'_L q h2, (B.ev_mem_forms _).1.proj hzW]

/-- **A section on a surface with necks is sc-smooth**, if it is given on every neck, for `s ≥ s₂`, by an sc-smooth map into the pair space, and near every other point of the surface it has the values of an sc-smooth map. -/
theorem isScSmooth_of_necks (hU : IsScDomain G U) {s₂ : 𝒩 → ℝ} (hs : ∀ n, (𝒮.𝒯 n).s₀ + 2 ≤ s₂ n) (hneck : ∀ p₀ ∈ U, ∀ n, 𝒮.SmoothOnNeck M U f (s₂ n) n p₀) (hcore : ∀ p₀ ∈ U, ∀ y, (∀ n, y ∉ 𝒮.tail n (s₂ n)) → IsSmoothNear B hℓ U f p₀ y) : IsScSmooth U f :=
  isScSmooth_of_isSmoothNear hU fun p₀ hp₀ y => by
    by_cases hy : ∃ n, y ∈ 𝒮.tail n (s₂ n)
    · obtain ⟨n, hn⟩ := hy
      exact (hneck p₀ hp₀ n).smoothNear hU (hs n) hn
    · exact hcore p₀ hp₀ y (not_exists.1 hy)

/-- **The conditions are necessary**: an sc-smooth map satisfies both. In particular they hold for every sc-operator into the forms. -/
theorem _root_.Polyfold.IsScSmooth.smoothOnNeck (h : IsScSmooth U f) (hU : IsScDomain G U) {s₂ : ℝ} (hs : 0 < s₂) (n : 𝒩) (p₀ : G 0) : 𝒮.SmoothOnNeck M U f s₂ n p₀ :=
  ⟨univ, isOpen_univ, mem_univ _, fun p => (M n).ρ' 0 (f p), by rw [inter_univ]; exact IsScSmooth.comp hU (isScDomain_univ _) (((M n).ρ').isScSmooth (isScDomain_univ _)) h (mapsTo_univ _ _),
    fun _ _ _ _ _ hu hv b _ hq => hu.eq_on hv b (hs.trans_le hq)⟩

end NeckSystem

end SFT
