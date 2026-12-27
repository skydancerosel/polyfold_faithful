import SFT.Orientation.EndCoord
import SFT.Orientation.FrameAsy
import SFT.Orientation.FloorConst

/-!
# The orientation of the linearized operator of a map with ends over periodic orbits

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 and Remark 1.9.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

`(a, u)` is a map from a noded surface with punctures to `ℝ × Q`, with ends over periodic orbits. `floorSec` is the operator `∂̄ + A` on the sections of `(a, u)^* T(ℝ × Q)` which decay at the punctures. An orientation of every periodic orbit is chosen by `𝔉 : OrbitFrames`, together with a trivialization of the contact planes along the simple orbits. The data `𝒪 : OrbitData` consist of holomorphic coordinates at the punctures and parametrizations of the orbits; for the trivializations of `𝔉` the coordinate determines an asymptotic marker.

* `OrbitData.Uses 𝔉`: the data use the trivializations of `𝔉`, and the weights of the surface at the punctures are those of the orbits.
* `LimFrames`: frames at the punctures which tend to the trivializations of the orbits; `LimFrames.ends`: the orientations of the ends.
* **`mapOr`**: the orientation of `floorSec` for an order `l = (x₁, …, x_r)` of the punctures, `o = cx ⊗ o_{x₁} ⊗ … ⊗ o_{x_r}`. **`mapOr_spec`**: it is the one for every choice of the frames with these limits, of the cut-off functions and of the maps on the cylinders.
* **`mapOr_perm`**: the change of the order; the sign is the Koszul sign for the parities of the orbits.
* **`mapOr_sg`**: other orientations of the orbits.
* **`mapOr_turn`**: the rotation of the markers by `j_x / κ_x` changes the orientation by `(-1)^{Σ j_x}`, the sum over the punctures with bad orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ)

namespace OrbitData

lemma k_ne {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q] (P : PeriodicOrbit E Q) : (P.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 P.one_le)

variable (𝒪 : OrbitData W J a u)

/-- The periodic orbit at the puncture `x`. -/
def at_ (x : W.Γ) : orbits H := ⟨𝒪.P x, (𝒪.end_ x).reeb⟩

/-- **The data use the trivializations of `𝔉`**, and the weights on the level `m` are those of `𝔉`. -/
structure Uses {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) (m : ℕ) : Prop where
  ψ_eq : ∀ x, 𝒪.ψ x = 𝔉.ψ (𝒪.at_ x)
  w_eq : ∀ x : W.Γ, d.δ (some (𝒪.at_ x)) = W.w m x.1

/-- **The coordinates `e^{2π(c_x + i j_x / κ_x)} φ_x`**: the markers are rotated by the angles `j_x / κ_x`. The parametrizations of the orbits are the same. -/
def turn (c : W.Γ → ℝ) (j : W.Γ → ℕ) : OrbitData W J a u where
  φ x := expChart (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹) (𝒪.φ x)
  ε := 𝒪.ε
  c x := ((𝒪.end_ x).chart (isHolChart_expChart (𝒪.end_ x).end_.hol (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) (angle_expChart (𝒪.end_ x).end_.hol _ _) (j := j x) (by
    have := k_ne (𝒪.P x)
    push_cast; field_simp)).choose
  P := 𝒪.P
  γ := 𝒪.γ
  end_ x := ((𝒪.end_ x).chart (isHolChart_expChart (𝒪.end_ x).end_.hol (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) (angle_expChart (𝒪.end_ x).end_.hol _ _) (j := j x) (by
    have := k_ne (𝒪.P x)
    push_cast; field_simp)).choose_spec
  ψ := 𝒪.ψ
  hψ := 𝒪.hψ

/-- The loop at a puncture is a covering. -/
theorem exists_loop_cover (x : W.Γ) : ∃ T : SmLoop (SumV (GWMemoir.StdE (n - 1))), 𝒪.loop x = T.cover (𝒪.P x).k := by
  have h1 : 𝒪.orb x = _ := orbS_cover (𝒪.end_ x).reeb (𝒪.isFor x)
  unfold loop
  split_ifs
  · exact ⟨_, (congrArg sumSmLoop h1).trans (sumSmLoop_cover _ _)⟩
  · exact ⟨_, (congrArg (fun S => (sumSmLoop S).neg) h1).trans ((congrArg SmLoop.neg (sumSmLoop_cover _ _)).trans (cover_neg _ _))⟩

theorem loop_rot (x : W.Γ) (j : ℕ) : rotS (𝒪.loop x) (j * ((𝒪.P x).k : ℝ)⁻¹) = 𝒪.loop x := by
  obtain ⟨T, hT⟩ := 𝒪.exists_loop_cover x
  rw [hT]; exact (rotS_cover T (𝒪.P x).one_le j).symm

/-- The rotation by `j/κ` changes the angle of the frames by an integer. -/
theorem exists_sk_rot (x : W.Γ) (j : ℕ) : ∃ N : ℤ, ∀ t : ℝ, 𝒪.sk x * (t + j * ((𝒪.P x).k : ℝ)⁻¹) = 𝒪.sk x * t + N := by
  have hk : ((𝒪.P x).k : ℝ) ≠ 0 := k_ne (𝒪.P x)
  rcases (𝒪.end_ x).sign with e | e
  · exact ⟨j, fun t => by rw [sk, e]; push_cast; field_simp⟩
  · exact ⟨-j, fun t => by rw [sk, e]; push_cast; field_simp; ring⟩

theorem Uses.turn {𝒪 : OrbitData W J a u} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) (c : W.Γ → ℝ) (j : W.Γ → ℕ) : (𝒪.turn c j).Uses 𝔉 m := ⟨hU.ψ_eq, hU.w_eq⟩

theorem Uses.sg {𝒪 : OrbitData W J a u} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) (j : orbits H → ℕ) : 𝒪.Uses (𝔉.sg j) m := ⟨hU.ψ_eq, hU.w_eq⟩

/-- **Every map with ends over periodic orbits has data which use `𝔉`**, if the weights are those of the orbits. The coordinates are rotated. -/
theorem exists_uses {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) (hw : ∀ x : W.Γ, d.δ (some (𝒪.at_ x)) = W.w m x.1) : ∃ 𝒪' : OrbitData W J a u, 𝒪'.Uses 𝔉 m ∧ 𝒪'.P = 𝒪.P ∧ 𝒪'.ε = 𝒪.ε := by
  choose γ hγ hγ' using fun x => 𝔉.isFor (𝒪.at_ x)
  choose ϑ hϑ using fun x => (𝒪.end_ x).exists_rotChart (hγ x)
  exact ⟨⟨fun x => rotChart (ϑ x) (𝒪.φ x), 𝒪.ε, 𝒪.c, 𝒪.P, γ, hϑ, fun x => 𝔉.ψ (𝒪.at_ x), hγ'⟩, ⟨fun _ => rfl, hw⟩, rfl, rfl⟩

end OrbitData

namespace Orientation

/-! ## 1. Frames with the limits given by the trivializations -/

/-- **Frames at the punctures which tend to the trivializations of the orbits.** -/
structure LimFrames (𝒪 : OrbitData W J a u) where
  Θ : ∀ _ : W.Γ, (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)
  at_x : ∀ x, (Θ x).x = x.1
  mem : ∀ x, (Θ x).x ∈ (Θ x).U
  cx : ∀ x, (Θ x).J₀ = sumCS (stdCS (n - 1))
  loop : ∀ x, (Θ x).loop = 𝒪.loop x
  chart : ∀ x, (Θ x).φ = 𝒪.φ x
  limG : ∀ x k m, P1WiEnd k (W.w m (Θ x).x) fun p => (Θ x).Λ (X.polar (Θ x).φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)
  limL : ∀ x k m, P1WiEnd k (W.w m (Θ x).x) fun p => (Θ x).Λ' (X.polar (Θ x).φ p) - oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)

namespace LimFrames

variable {𝒜 h} {𝒪 : OrbitData W J a u}

variable (𝒜 h 𝒪) in
/-- **They exist.** -/
theorem nonempty : Nonempty (LimFrames 𝒜 h 𝒪) := by
  have key : ∀ x : W.Γ, ∃ Θ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u), Θ.x = x.1 ∧ Θ.x ∈ Θ.U ∧ Θ.J₀ = sumCS (stdCS (n - 1)) ∧ Θ.loop = 𝒪.loop x ∧ Θ.φ = 𝒪.φ x ∧
      (∀ k m, P1WiEnd k (W.w m Θ.x) fun p => Θ.Λ (X.polar Θ.φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧ ∀ k m, P1WiEnd k (W.w m Θ.x) fun p => Θ.Λ' (X.polar Θ.φ p) - oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2) := fun x => by
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := 𝒪.exists_asymForm_eq 𝒜 h x
    obtain ⟨Θ, k1, k2, k3, k4, k5, k6, k7⟩ := Ψ.exists_frame_asy (isZeroOrder_mapTerm 𝒜 h) (Or.inl x.2)
    refine ⟨Θ, k1, k2, k3.trans h1, Subtype.ext (k4.trans h2), k5.trans h3, fun k m => ?_, fun k m => ?_⟩
    · have := k6 k m; rwa [h4, ← k5, ← k1] at this
    · have := k7 k m; rwa [h5, ← k5, ← k1] at this
  choose Θ h1 h2 h3 h4 h5 h6 h7 using key
  exact ⟨⟨Θ, h1, h2, h3, h4, h5, h6, h7⟩⟩

variable (L L' : LimFrames 𝒜 h 𝒪)

/-- The frames. -/
def pf : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u) := ⟨fun _ => SumV (GWMemoir.StdE (n - 1)), L.Θ, L.at_x, L.mem⟩

lemma smooth_rate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → F} (hG : ContDiff ℝ ∞ G) (c : ℝ) : ContDiff ℝ ∞ fun t : ℝ => G (c * t) := hG.comp (contDiff_const.mul contDiff_id)

/-- `ε_x κ_x` is an integer. -/
lemma exists_sk (x : W.Γ) : ∃ N : ℤ, 𝒪.sk x = N := by
  rcases (𝒪.end_ x).sign with e | e
  · exact ⟨(𝒪.P x).k, by rw [OrbitData.sk, e]; push_cast; ring⟩
  · exact ⟨-(𝒪.P x).k, by rw [OrbitData.sk, e]; push_cast; ring⟩

lemma oG_per (x : W.Γ) (t : ℝ) : oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (t + 1)) = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := by
  obtain ⟨N, hN⟩ := exists_sk (𝒪 := 𝒪) x
  rw [mul_add, mul_one, hN, oG_add_int 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x)]

lemma oL_per (x : W.Γ) (t : ℝ) : oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (t + 1)) = oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := by
  obtain ⟨N, hN⟩ := exists_sk (𝒪 := 𝒪) x
  rw [mul_add, mul_one, hN, oL_add_int 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x)]

/-- The identity of the fibres, for two systems of frames. -/
def iso : EndIso L.pf L'.pf where
  γ _ := .refl ℝ _
  chart x := (L'.chart x).trans (L.chart x).symm
  cx x v := by
    change (L.Θ x).J₀.J v = (L'.Θ x).J₀.J v
    rw [L.cx, L'.cx]
  loop x t v := by
    change (L.Θ x).loop.1 t v = (L'.Θ x).loop.1 t v
    rw [L.loop, L'.loop]

theorem lim_iso : (L.iso L').Lim (BunMap.one (isMatched_mapBundle 𝒜 h)) := fun x k m =>
  lim_inFrames_one (isMatched_mapBundle 𝒜 h) (Φ := L.Θ x) (Φ' := L'.Θ x) ((L'.chart x).trans (L.chart x).symm) ((L'.at_x x).trans (L.at_x x).symm) (Or.inl (L.at_x x ▸ x.2)) (L.mem x)
    (smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (oG_per x) (smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (oL_per x) (fun t v => oL_oG 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x) _ v) (L.limG x)
    (fun k m => by have := L'.limL x k m; rwa [L'.at_x, L'.chart, ← L.at_x x, ← L.chart x] at this) k m

/-! ## 2. The orientations of the ends -/

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

open Classical in
/-- The loop of the frame is the one of `𝔉`. -/
theorem loop_eq (hU : 𝒪.Uses 𝔉 m) (x : W.Γ) : 𝔉.endLoop (𝒪.ε x = 1) (𝒪.at_ x) = (L.pf.Φ x).loop := by
  have key : ∀ (ψ ψ' : SpecialCoord J (stdCS (n - 1))) (e : ψ = ψ') (h1 : ψ.IsFor (𝒪.P x)) (h2 : ψ'.IsFor (𝒪.P x)), orbS (𝒪.end_ x).reeb h1 = orbS (𝒪.end_ x).reeb h2 := by rintro ψ _ rfl _ _; rfl
  have h1 : 𝔉.loop (𝒪.at_ x) = 𝒪.orb x := key _ _ (hU.ψ_eq x).symm _ _
  change _ = (L.Θ x).loop
  rw [L.loop, OrbitFrames.endLoop, OrbitData.loop, h1]

open Classical in
/-- **The orientations of the ends**, from the orientations of the orbits. -/
def ends (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : EndOrs L.pf m ℓ := fun x =>
  endCast (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := (L.pf.Φ x).loop) m (L.pf.Φ x).gap) (L.cx x).symm (L.loop_eq hU x) ((hU.w_eq x).trans (by rw [L.pf.at_x])) (𝔉.endO (𝒪.ε x = 1) (𝒪.at_ x) hk)

theorem ors_iso (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : (L.iso L').ors hℓ (L.ends hU hk) = L'.ends hU hk := funext fun x =>
  (glue_mapE_refl hk _ _ ((L.cx x).trans (L'.cx x).symm) ((L.loop x).trans (L'.loop x).symm) ((L.iso L').w_eq m x) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

/-- The parity of the operator at a puncture is the parity of the orbit. -/
theorem endPr_eq (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) (x : W.Γ) : endPr L.pf m ℓ x = orbitParity (𝒪.at_ x).2 (𝔉.isFor (𝒪.at_ x)) (OrbitFrames.nondeg_orbit d (𝒪.at_ x)) := by
  classical
  rw [← 𝔉.par_endO (𝒪.ε x = 1) (𝒪.at_ x) hk]
  exact congrArg Nat.cast (par_endCast (k := ℓ + m) (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := (L.pf.Φ x).loop) m (L.pf.Φ x).gap) (L.cx x).symm (L.loop_eq hU x) ((hU.w_eq x).trans (by rw [L.pf.at_x]))).symm

theorem ends_sg (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) (j : orbits H → ℕ) (x : W.Γ) : L.ends (hU.sg j) hk x = sgn (j (𝒪.at_ x)) (L.ends hU hk x) := by
  classical
  exact (congrArg _ (𝔉.endO_sg (𝒪.ε x = 1) (𝒪.at_ x) hk j)).trans (endCast_sgn _ _ _ _ _ _ _)

/-- **The same frames for the rotated coordinates.** -/
def turn (c : W.Γ → ℝ) (j : W.Γ → ℕ) : LimFrames 𝒜 h (𝒪.turn c j) where
  Θ x := chartFrame (L.Θ x) (isZeroOrder_mapTerm 𝒜 h) (Or.inl (L.at_x x ▸ x.2)) (L.mem x) (isHolChart_expChart (L.Θ x).hφ (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) (angle_expChart (L.Θ x).hφ _ _)
  at_x := L.at_x
  mem x := ⟨L.mem x, (L.Θ x).hφ.1⟩
  cx := L.cx
  loop x := (congrArg (fun S => rotS S (j x * ((𝒪.P x).k : ℝ)⁻¹)) (L.loop x)).trans (𝒪.loop_rot x (j x))
  chart x := congrArg (expChart _ _) (L.chart x)
  limG x k m := by
    obtain ⟨N, hN⟩ := 𝒪.exists_sk_rot x (j x)
    have h1 := end_chart (L.Θ x).hφ (isHolChart_expChart (L.Θ x).hφ (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) (angle_expChart (L.Θ x).hφ _ _) (f := (L.Θ x).Λ) (smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (oG_per x)
      (Nat.le_add_left 2 k) (W.lt m _) (L.limG x (k + 2) m)
    refine (h1.mono (Nat.le_add_right k 2)).congr (s₁ := 0) fun p _ => ?_
    simp only [hN, oG_add_int 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x)]; rfl
  limL x k m := by
    obtain ⟨N, hN⟩ := 𝒪.exists_sk_rot x (j x)
    have h1 := end_chart (L.Θ x).hφ (isHolChart_expChart (L.Θ x).hφ (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) (angle_expChart (L.Θ x).hφ _ _) (f := (L.Θ x).Λ') (smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (oL_per x)
      (Nat.le_add_left 2 k) (W.lt m _) (L.limL x (k + 2) m)
    refine (h1.mono (Nat.le_add_right k 2)).congr (s₁ := 0) fun p _ => ?_
    simp only [hN, oL_add_int 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x)]; rfl

open Classical in
/-- **The rotation of the orientations of the ends**: `(-1)^{j_x}` at the bad orbits. -/
theorem rotEnds_ends (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) (c : W.Γ → ℝ) (j : W.Γ → ℕ) (x : W.Γ) :
    rotEnds L.pf (isZeroOrder_mapTerm 𝒜 h) (fun x => isHolChart_expChart (L.Θ x).hφ (c x) (j x * ((𝒪.P x).k : ℝ)⁻¹)) (fun x => angle_expChart (L.Θ x).hφ _ _) (L.ends hU hk) x = sgn (j x * if IsBad H (𝒪.P x) then 1 else 0) ((L.turn c j).ends (hU.turn c j) hk x) := by
  have h1 := endCast_rot (k := ℓ + m) (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := (L.pf.Φ x).loop) m (L.pf.Φ x).gap) (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := ((L.turn c j).pf.Φ x).loop) m ((L.turn c j).pf.Φ x).gap) (𝔉.endLoop_rot (𝒪.ε x = 1) (𝒪.at_ x) (j x)) rfl
    (L.cx x).symm (L.loop_eq hU x) ((L.turn c j).loop_eq (hU.turn c j) x) ((hU.w_eq x).trans (by rw [L.pf.at_x])) (𝔉.endO (𝒪.ε x = 1) (𝒪.at_ x) hk)
  exact h1.trans ((congrArg (endCast _ _ _ _ _) (𝔉.rot_endO (𝒪.ε x = 1) (𝒪.at_ x) hk (j x))).trans (endCast_sgn _ _ _ _ _ _ _))

/-- The frames for the rotated coordinates. -/
theorem pf_turn (c : W.Γ → ℝ) (j : W.Γ → ℕ) : (L.turn c j).pf = rotFrames L.pf (isZeroOrder_mapTerm 𝒜 h) c fun x => j x * ((𝒪.P x).k : ℝ)⁻¹ := rfl

end LimFrames

/-! ## 3. The orientation of the operator -/

section Main

variable [Fintype W.Γ] [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) {l l' : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **The orientation of the linearized operator** on the decaying sections: `cx ⊗ o_{x₁} ⊗ … ⊗ o_{x_r}` for the order `l = (x₁, …, x_r)` of the punctures. The ends are glued in one after the other, `x₁` first. -/
def mapOr : Or (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m) :=
  (exists_unique_surfOr (exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := (LimFrames.nonempty 𝒜 h 𝒪).some.pf) (N := fun _ => univ) fun _ => univ_mem).choose (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds)
    ((LimFrames.nonempty 𝒜 h 𝒪).some.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) (List.nodup_reverse.2 hl) fun x => List.mem_reverse.2 (hl' x)).choose

/-- **The orientation does not depend on the choices**: it is obtained from all frames which tend to the trivializations of the orbits, and from all cut-off functions. -/
theorem mapOr_spec (L : LimFrames 𝒜 h 𝒪) (𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m) :
    IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse (mapOr 𝒜 h hℓ hU hl hl') := by
  have h1 : IsSurfOr _ _ _ _ _ _ (mapOr 𝒜 h hℓ hU hl hl') := (exists_unique_surfOr (exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := (LimFrames.nonempty 𝒜 h 𝒪).some.pf) (N := fun _ => univ) fun _ => univ_mem).choose (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h)
    (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) ((LimFrames.nonempty 𝒜 h 𝒪).some.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) (List.nodup_reverse.2 hl) fun x => List.mem_reverse.2 (hl' x)).choose_spec.1
  have h2 := IsSurfOr.tr ((LimFrames.nonempty 𝒜 h 𝒪).some.lim_iso L) (hA₁ := isZeroOrder_mapTerm 𝒜 h) (hE₁ := exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) 𝒞 h1
  exact Eq.mp (congrArg₂ (fun u r => IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) u l.reverse r) ((LimFrames.nonempty 𝒜 h 𝒪).some.ors_iso hℓ L hU (hℓ.trans (Nat.le_add_right ℓ m))) (tr_self _ _)) h2

/-- **Uniqueness.** -/
theorem eq_mapOr (L : LimFrames 𝒜 h 𝒪) (𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m) {r : Or (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)}
    (hr : IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse r) : r = mapOr 𝒜 h hℓ hU hl hl' :=
  hr.unique (mapOr_spec 𝒜 h hℓ hU hl hl' L 𝒞)

variable (𝒪 𝔉) in
/-- The parity of the periodic orbit at a puncture. -/
def ptPr (x : W.Γ) : ZMod 2 := orbitParity (𝒪.at_ x).2 (𝔉.isFor (𝒪.at_ x)) (OrbitFrames.nondeg_orbit d (𝒪.at_ x))

/-- **Another order of the punctures** changes the orientation by the Koszul sign for the parities of the periodic orbits. -/
theorem mapOr_perm (hp : l.Perm l') : mapOr 𝒜 h hℓ hU (hp.nodup_iff.1 hl) (fun x => hp.mem_iff.1 (hl' x)) = sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l.reverse l'.reverse) (mapOr 𝒜 h hℓ hU hl hl') := by
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h 𝒪
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  have h1 := (mapOr_spec 𝒜 h hℓ hU hl hl' L 𝒞).perm ((List.reverse_perm l).trans (hp.trans (List.reverse_perm l').symm))
  rw [show endPr L.pf m ℓ = ptPr 𝒪 𝔉 from funext fun x => L.endPr_eq hU (hℓ.trans (Nat.le_add_right ℓ m)) x] at h1
  exact (eq_mapOr 𝒜 h hℓ hU _ _ L 𝒞 h1).symm

lemma sgZ_sgn_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : FredholmOp E F} {n : ℕ} {z : ZMod 2} (hz : z = n) (r : Or T) : sgZ z (sgn n r) = r := by
  rw [hz, sgZ_cast, sgn_sgn]; exact sgn_of_even (Even.add_self n) r

lemma sum_reverse_eq {f : W.Γ → ZMod 2} (hl : l.Nodup) (hl' : ∀ x, x ∈ l) : (l.reverse.map f).sum = ∑ x, f x := by
  rw [List.map_reverse, List.sum_reverse, ← List.sum_toFinset f hl, Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hl' x)]

/-- **Another choice of the orientations** `(-1)^{j(P)} o_P` of the periodic orbits. -/
theorem mapOr_sg (j : orbits H → ℕ) : mapOr 𝒜 h hℓ (hU.sg j) hl hl' = sgZ (∑ x, (j (𝒪.at_ x) : ZMod 2)) (mapOr 𝒜 h hℓ hU hl hl') := by
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h 𝒪
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  have h1 := (mapOr_spec 𝒜 h hℓ hU hl hl' L 𝒞).change fun x => (j (𝒪.at_ x) : ZMod 2)
  rw [show (fun x => sgZ (j (𝒪.at_ x) : ZMod 2) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m)) x)) = L.ends (hU.sg j) (hℓ.trans (Nat.le_add_right ℓ m)) from
    funext fun x => (sgZ_cast _ _).trans (L.ends_sg hU _ j x).symm, sum_reverse_eq hl hl'] at h1
  exact (eq_mapOr 𝒜 h hℓ (hU.sg j) hl hl' L 𝒞 h1).symm

open Classical in
/-- **The rotation of the asymptotic markers** by the angles `j_x / κ_x`, `κ_x` the multiplicity of the periodic orbit at `x`: the orientation changes by `(-1)^{Σ j_x}`, the sum over the punctures `x` with bad orbits. The coordinates may be multiplied by positive numbers `e^{2πc_x}` in addition; this does not change the orientation. -/
theorem mapOr_turn (c : W.Γ → ℝ) (j : W.Γ → ℕ) : mapOr 𝒜 h hℓ (hU.turn c j) hl hl' = sgZ (∑ x, (j x : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) (mapOr 𝒜 h hℓ hU hl hl') := by
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h 𝒪
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := rotFrames L.pf (isZeroOrder_mapTerm 𝒜 h) c fun x => j x * ((𝒪.P x).k : ℝ)⁻¹) (N := fun _ => univ) fun _ => univ_mem
  have hk : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
  have h1 := IsSurfOr.rot c (fun x => j x * ((𝒪.P x).k : ℝ)⁻¹) (mapOr_spec 𝒜 h hℓ hU hl hl' L 𝒞) 𝒞'
  have h2 := IsSurfOr.change (fun x => (j x : ZMod 2) * if IsBad H (𝒪.P x) then 1 else 0) h1
  rw [sum_reverse_eq hl hl'] at h2
  refine (eq_mapOr 𝒜 h hℓ (hU.turn c j) hl hl' (L.turn c j) 𝒞' (Eq.mp (congrArg (fun u => IsSurfOr 𝒞' (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) u l.reverse _) (funext fun x => ?_)) h2)).symm
  exact (congrArg (sgZ _) (L.rotEnds_ends hU hk c j x)).trans (sgZ_sgn_self (by push_cast; rfl) _)

end Main

end Orientation

end SFT
