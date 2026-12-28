import SFT.Compactness.NeckKind
import SFT.Compactness.GluedPubForms
import SFT.Building.PubDegeneration

/-!
# The two sides of a neck of a building

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1 to 7.3 and 10.2.3.  The proofs are ours.

One glued surface `Y_n` and one holomorphic building on it are considered.  At a nodal pair of `X` the building has the form of a model on each side.

* `SideData`: a kind with constants; `PairData`: the forms on the two sides and the relations between them.
* `PairData.symm`: the pair in the other order.
* **`exists_pairData_glued`**: a pair which is glued.  **`exists_pairData_node`**: an inner node.  **`exists_pairData_iface`**: an interface.
* **`exists_pairData`**: every nodal pair of `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Φ : Q → RN N} {M : ℕ} {Y : ℕ → NodalSurface M} {D : GluedSeq Y} {n : ℕ}

/-! ## 1. Preparations -/

/-- A smaller rate. -/
theorem _root_.SFT.DecaysOn.mono_rate {S C μ μ' R : ℝ} {fin : Prop} {f : ℝ × ℝ → SFT.Tgt N} (h : DecaysOn S C μ fin R f) (hS : 0 ≤ S) (hC : 0 ≤ C) (hμ : μ' ≤ μ) : DecaysOn S C μ' fin R f where
  smooth := h.smooth
  periodic := h.periodic
  bound j hj p h1 h2 := (h.bound j hj p h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hμ (hS.trans h1.le)))) hC)

theorem DecaysBoth.mono_rate {S C μ μ' R : ℝ} {fin : Prop} {F G : ℝ × ℝ → SFT.Tgt N} (h : DecaysBoth S C μ fin R F G) (hS : 0 ≤ S) (hC : 0 ≤ C) (hμ : μ' ≤ μ) : DecaysBoth S C μ' fin R F G :=
  ⟨h.left.mono_rate hS hC hμ, fun hf ϑ => (h.right hf ϑ).mono_rate hS hC hμ⟩

/-- On an infinite cylinder. -/
theorem DecaysBoth.of_left {S C μ R : ℝ} {fin : Prop} {F G : ℝ × ℝ → SFT.Tgt N} (hf : ¬ fin) (h : DecaysOn S C μ False 0 fun p => F p - G p) : DecaysBoth S C μ fin R F G :=
  ⟨⟨by simpa [hf] using h.smooth, fun s t h1 _ => h.periodic s t h1 fun h => h.elim, fun j hj p h1 _ => h.bound j hj p h1 fun h => h.elim⟩, fun h => absurd h hf⟩

theorem DecaysBoth.left_inf {S C μ R : ℝ} {fin : Prop} {F G : ℝ × ℝ → SFT.Tgt N} (hf : ¬ fin) (h : DecaysBoth S C μ fin R F G) : DecaysOn S C μ False 0 fun p => F p - G p :=
  ⟨by simpa [hf] using h.left.smooth, fun s t h1 _ => h.left.periodic s t h1 fun h => absurd h hf, fun j hj p h1 _ => h.left.bound j hj p h1 fun h => absurd h hf⟩

/-- The phase of a model may be taken in `[0, 1]`, in the same class. -/
theorem exists_phase_class (κ : EndKind H) (c m : ℝ) (q : Q) : ∃ m' ∈ Icc (0 : ℝ) 1, neckModel Φ κ c m' q = neckModel Φ κ c m q ∧ (m' : S¹) = (m : S¹) := by
  refine ⟨Int.fract m, ⟨Int.fract_nonneg m, (Int.fract_lt_one m).le⟩, by rw [← neckModel_int κ c (Int.fract m) ⌊m⌋, Int.fract_add_floor], ?_⟩
  have h : ((⌊m⌋ : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊m⌋, by simp⟩
  conv_rhs => rw [← Int.fract_add_floor m, AddCircle.coe_add, h, add_zero]

/-- A holomorphic chart whose inverse is known on the unit disc. -/
theorem isHolChart_of_symm {y : nodalPts D.X} {φ : OpenPartialHomeomorph (Y n).S ℂ} (hφ : HolChart (Y n).j φ) (ht : ball 0 1 ⊆ φ.target) (hs : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z = D.toY n ((D.𝒟.chart y).symm z)) :
    (NodedSurface.ofNodal (Y n)).IsHolChart φ (D.toY n y.1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hA := attachDisk_nodal (𝒟 := D.𝒟) y
  have h1 : (D.𝒟.chart y).symm 0 = y.1 := by rw [← hA.zero, (D.𝒟.chart y).left_inv hA.mem]
  have h2 : φ.symm 0 = D.toY n y.1 := by rw [hs 0 h0, h1]
  refine ⟨h2 ▸ φ.map_target (ht h0), by rw [← h2]; exact φ.right_inv (ht h0), fun z hz => ⟨(hφ.smooth z hz).mdifferentiableAt (by simp), hφ.holo z hz⟩⟩

/-- The number of an angle depends on the charts near the points only. -/
theorem angleNum_congr {X : NodedSurface} {A : Set (E2 × E2)} {φ φ' ψ ψ' : OpenPartialHomeomorph X.S ℂ} {x y : X.S} {r : Circle} (h : AngleNum X A φ φ' x y r) (h1 : ψ =ᶠ[𝓝 x] φ) (h2 : ψ' =ᶠ[𝓝 y] φ') : AngleNum X A ψ ψ' x y r := fun v w => by
  have e1 : X.dφ ψ x v = X.dφ φ x v := congrArg (fun T : E2 →L[ℝ] ℂ => T v) h1.mfderiv_eq
  have e2 : X.dφ ψ' y w = X.dφ φ' y w := congrArg (fun T : E2 →L[ℝ] ℂ => T w) h2.mfderiv_eq
  rw [e1, e2]; exact h v w

theorem eventuallyEq_of_symm {S : Type} [TopologicalSpace S] {φ ψ : OpenPartialHomeomorph S ℂ} {x : S} (hx : x ∈ φ.source) (h0 : φ x = 0) (hφ : ball 0 1 ⊆ φ.target) (hψ : ball 0 1 ⊆ ψ.target) (h : ∀ z ∈ ball (0 : ℂ) 1, ψ.symm z = φ.symm z) : ψ =ᶠ[𝓝 x] φ := by
  have h1 : ∀ᶠ y in 𝓝 x, φ y ∈ ball (0 : ℂ) 1 := (φ.continuousAt hx).eventually (by rw [h0]; exact ball_mem_nhds _ one_pos)
  filter_upwards [h1, φ.open_source.mem_nhds hx] with y hy hys
  have h2 : ψ.symm (φ y) = y := by rw [h _ hy, φ.left_inv hys]
  conv_lhs => rw [← h2]
  exact ψ.right_inv (hψ hy)

/-! ## 2. The data of a pair -/

/-- A kind with constants. -/
structure SideData (H : StableHamiltonian E Q k) where
  κ : EndKind H
  c : ℝ
  m : ℝ
  q : Q

/-- The chart condition of the field `angleNum` of `NodeForms`, for one building. -/
def HasAngleNum (D : GluedSeq Y) (n : ℕ) (B : BuildingData H (NodedSurface.ofNodal (Y n))) (y : nodalPts D.X) (ϑ : ℝ) : Prop :=
  ∃ r : Circle, (r : ℂ) = expPolar (0, ϑ) ∧ ∀ φ φ' : OpenPartialHomeomorph (Y n).S ℂ, HolChart (Y n).j φ → HolChart (Y n).j φ' → ball 0 1 ⊆ φ.target → ball 0 1 ⊆ φ'.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z = D.toY n ((D.𝒟.chart y).symm z)) →
    (∀ z ∈ ball (0 : ℂ) 1, φ'.symm z = D.toY n ((D.𝒟.chart (partner y)).symm z)) → AngleNum (NodedSurface.ofNodal (Y n)) (B.angle (D.toY n y.1) (D.toY n (partner y).1)) φ φ' (D.toY n y.1) (D.toY n (partner y).1) r

/-- The building on the neck at `y`, in the coordinates `(s, t)`. -/
abbrev nodeRead (D : GluedSeq Y) (n : ℕ) (B : BuildingData H (NodedSurface.ofNodal (Y n))) (Φ : Q → RN N) (y : nodalPts D.X) : ℝ × ℝ → SFT.Tgt N := neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ B.a B.u fun z => D.toY n ((D.𝒟.chart y).symm z)

/-- **The data of a nodal pair** `y`, `y'` of `X` for one building: the forms on the two sides and the relations between them. -/
structure PairData (D : GluedSeq Y) (n : ℕ) (B : BuildingData H (NodedSurface.ofNodal (Y n))) (Φ : Q → RN N) (rate : EndKind H → ℝ) (S C : ℝ) (K : Set (EndKind H)) (y : nodalPts D.X) (ϑ : ℝ) (d d' : SideData H) : Prop where
  near : DecaysBoth S C (rate d.κ) ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ y) (neckModel Φ d.κ d.c d.m d.q)
  near' : DecaysBoth S C (rate d'.κ) ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ (partner y)) (neckModel Φ d'.κ d'.c d'.m d'.q)
  mem : d.κ ∈ K ∨ d'.κ ∈ K
  phase : d.m ∈ Icc (0 : ℝ) 1 ∧ d'.m ∈ Icc (0 : ℝ) 1 ∧ ϑ ∈ Icc (0 : ℝ) 1
  kind : d'.κ = d.κ.flip
  shift : (D.c n).at' y ≠ 0 ∨ d.κ = none → d'.c = d.c + d.κ.slope * neckLen ((D.c n).at' y)
  angle : (d'.m : S¹) = ((d.m + d.κ.wind * ϑ : ℝ) : S¹)
  point : d'.q = d.q
  dir : (D.c n).at' y ≠ 0 → (D.c n).at' y / (‖(D.c n).at' y‖ : ℂ) = expPolar (0, ϑ)
  node : (D.c n).at' y = 0 → d.κ = none → D.toY n y.1 ∉ B.punct ∧ D.toY n (partner y).1 ∉ B.punct
  pos : (D.c n).at' y = 0 → ∀ P, d.κ = some (P, true) → B.orbit (D.toY n y.1) = some P ∧ B.orbit (D.toY n (partner y).1) = some P ∧ B.IsIface (D.toY n y.1) (D.toY n (partner y).1) ∧ HasAngleNum D n B y ϑ
  neg : (D.c n).at' y = 0 → ∀ P, d.κ = some (P, false) → B.orbit (D.toY n y.1) = some P ∧ B.orbit (D.toY n (partner y).1) = some P ∧ B.IsIface (D.toY n (partner y).1) (D.toY n y.1) ∧ HasAngleNum D n B (partner y) ϑ

variable {B : BuildingData H (NodedSurface.ofNodal (Y n))} {rate : EndKind H → ℝ} {S C ϑ : ℝ} {K : Set (EndKind H)} {y : nodalPts D.X} {d d' : SideData H}

/-- **The pair in the other order.** -/
theorem PairData.symm (h : PairData D n B Φ rate S C K y ϑ d d') : PairData D n B Φ rate S C K (partner y) ϑ d' d := by
  have hk : d.κ = d'.κ.flip := by rw [h.kind, EndKind.flip_flip]
  have hsl : d'.κ.slope = -d.κ.slope := by rw [h.kind, EndKind.slope_flip]
  have hwd : d'.κ.wind = -d.κ.wind := by rw [h.kind, EndKind.wind_flip]
  constructor
  · rw [(D.c n).at_partner]; exact h.near'
  · rw [(D.c n).at_partner, partner_partner]; exact h.near
  · exact h.mem.symm
  · exact ⟨h.phase.2.1, h.phase.1, h.phase.2.2⟩
  · exact hk
  · rw [(D.c n).at_partner, hsl]
    intro h1
    rw [h.shift (h1.imp id fun h2 => by rw [hk, h2]; rfl)]; ring
  · rw [hwd]
    have e : ((d'.m + ((-d.κ.wind : ℤ) : ℝ) * ϑ : ℝ) : S¹) = (d'.m : S¹) + ((-(d.κ.wind * ϑ) : ℝ) : S¹) := by rw [← AddCircle.coe_add]; congr 1; push_cast; ring
    rw [e, h.angle, ← AddCircle.coe_add]; congr 1; ring
  · exact h.point.symm
  · rw [(D.c n).at_partner]; exact h.dir
  · rw [(D.c n).at_partner, partner_partner]
    exact fun h0 h1 => (h.node h0 (by rw [hk, h1]; rfl)).symm
  · rw [(D.c n).at_partner, partner_partner]
    intro h0 P h1
    obtain ⟨a1, a2, a3, a4⟩ := h.neg h0 P (by rw [hk, h1]; rfl)
    exact ⟨a2, a1, a3, a4⟩
  · rw [(D.c n).at_partner, partner_partner]
    intro h0 P h1
    obtain ⟨a1, a2, a3, a4⟩ := h.pos h0 P (by rw [hk, h1]; rfl)
    exact ⟨a2, a1, a3, a4⟩

/-! ## 3. A pair which is glued -/

theorem expPolar_mul_pt (p q : ℝ × ℝ) : expPolar (p + q) = expPolar p * expPolar q := by
  rw [expPolar, expPolar, expPolar, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast; ring

theorem expPolar_neckLen_of_dir {c : ℂ} (hc : c ≠ 0) (h : c / (‖c‖ : ℂ) = expPolar (0, ϑ)) : expPolar (neckLen c, ϑ) = c := by
  have h1 := norm_pos_iff.2 hc
  have h2 : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have h3 : expPolar (neckLen c, 0) = (‖c‖ : ℂ) := by
    rw [expPolar, neckLen]
    have : (-2 * Real.pi * (((-Real.log ‖c‖ / (2 * Real.pi) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) : ℂ) = ((Real.log ‖c‖ : ℝ) : ℂ) := by
      have := Real.pi_ne_zero
      push_cast; field_simp; simp
    dsimp only
    rw [this, ← Complex.ofReal_exp, Real.exp_log h1]
  have h4 : ((neckLen c, ϑ) : ℝ × ℝ) = (neckLen c, 0) + (0, ϑ) := by simp
  rw [h4, expPolar_mul_pt, h3, ← h, mul_div_cancel₀ _ h2]

theorem exists_pairData_glued (hc : (D.c n).at' y ≠ 0) (hS : 0 ≤ S) (hR : 2 * S + 4 ≤ neckLen ((D.c n).at' y)) (hr : ∀ κ, rate (EndKind.flip κ) = rate κ) {κ : EndKind H} (hκ : κ ∈ K) {c m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {q : Q}
    (h : DecaysBoth S C (rate κ) ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ y) (neckModel Φ κ c m q)) : ∃ ϑ d d', PairData D n B Φ rate S C K y ϑ d d' := by
  have h1 := norm_pos_iff.2 hc
  obtain ⟨ϑ, hϑ, e⟩ := exists_expPolar_circle (w := (D.c n).at' y / (‖(D.c n).at' y‖ : ℂ)) (by rw [norm_div, Complex.norm_real, norm_norm, div_self h1.ne'])
  obtain ⟨m', hm', e1, e2⟩ := exists_phase_class (Φ := Φ) κ.flip (c + κ.slope * neckLen ((D.c n).at' y)) (m + κ.wind * ϑ) q
  refine ⟨ϑ, ⟨κ, c, m, q⟩, ⟨κ.flip, c + κ.slope * neckLen ((D.c n).at' y), m', q⟩, h, ?_, Or.inl hκ, ⟨hm, hm', hϑ⟩, rfl, fun _ => rfl, e2, rfl, fun _ => e.symm, fun h0 => absurd h0 hc, fun h0 => absurd h0 hc, fun h0 => absurd h0 hc⟩
  dsimp only
  rw [e1, hr]
  refine h.reflect hc (fun p h2 h3 => ?_) hR
  -- the two points of the neck
  have h4 : ‖expPolar p‖ < 1 := by rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have h5 : ‖expPolar (neckLen ((D.c n).at' y) - p.1, ϑ - p.2)‖ < 1 := by rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; dsimp only; nlinarith [Real.pi_pos]
  have h6 : expPolar (neckLen ((D.c n).at' y) - p.1, ϑ - p.2) * expPolar p = (D.c n).at' y := by
    rw [← expPolar_mul_pt]; refine Eq.trans ?_ (expPolar_neckLen_of_dir hc e.symm); congr 1; exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
  have h7 : D.𝒟.RelAt (D.c n) y (D.𝒟.pt y (expPolar (neckLen ((D.c n).at' y) - p.1, ϑ - p.2))) (D.𝒟.pt (partner y) (expPolar p)) :=
    ⟨hc, SmallDiskStructure.pt_mem_disk h5.le h5, SmallDiskStructure.pt_mem_disk h4.le h4, by rw [SmallDiskStructure.chart_pt h5.le, SmallDiskStructure.chart_pt h4.le, h6]⟩
  have h8 : D.toY n ((D.𝒟.chart (partner y)).symm (expPolar p)) = D.toY n ((D.𝒟.chart y).symm (expPolar (neckLen ((D.c n).at' y) - p.1, ϑ - p.2))) := congrArg (D.iso n).φ h7.proj_eq.symm
  exact congrArg (fun x : (NodedSurface.ofNodal (Y n)).S => ((B.a x, Φ (B.u x)) : SFT.Tgt N)) h8

/-! ## 4. A pair which is not glued -/

/-- The form in a holomorphic chart of `Y_n` centred at the point. -/
theorem form_in_chart (hS : 0 ≤ S) {ρ c m : ℝ} {κ : EndKind H} {q : Q} {φ : OpenPartialHomeomorph (Y n).S ℂ} (hs : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z = D.toY n ((D.𝒟.chart y).symm z)) (hc : (D.c n).at' y = 0)
    (h : DecaysBoth S C ρ ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ y) (neckModel Φ κ c m q)) :
    DecaysOn S C ρ False 0 fun p => neckRead (S := (NodedSurface.ofNodal (Y n)).S) Φ B.a B.u φ.symm p - neckModel Φ κ c m q p :=
  (h.left_inf (not_not.2 hc)).congr' fun p h1 _ => by
    have h4 : expPolar p ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    exact congrArg (fun x : (NodedSurface.ofNodal (Y n)).S => ((B.a x, Φ (B.u x)) : SFT.Tgt N) - neckModel Φ κ c m q p) (hs _ h4)

theorem mem_nodes_toY (hc : (D.c n).at' y = 0) : s(D.toY n y.1, D.toY n (partner y).1) ∈ (Y n).nodes := GlueOne.mem_nodes_toZ (G := plainOne D n) hc

theorem eq_partner_of_mem {Z : NodalSurface M} {x y z : Z.S} (h : s(x, y) ∈ Z.nodes) (h' : s(x, z) ∈ Z.nodes) : z = y := by
  have a := mem_nodalPts_of_mem_nodes h
  have b := mem_nodalPts_of_mem_nodes h'
  have e1 := mem_nodes_iff (x := ⟨x, a.1⟩) (y := ⟨y, a.2⟩) |>.1 h
  have e2 := mem_nodes_iff (x := ⟨x, a.1⟩) (y := ⟨z, b.2⟩) |>.1 h'
  exact congrArg Subtype.val (e2.trans e1.symm)

/-- A nodal point of `Y_n` which is a puncture belongs to an interface. -/
theorem iface_of_mem (hB : B.IsCurveBuilding J) (hc : (D.c n).at' y = 0) (h : D.toY n y.1 ∈ B.punct) : B.IsIface (D.toY n y.1) (D.toY n (partner y).1) ∨ B.IsIface (D.toY n (partner y).1) (D.toY n y.1) := by
  have h1 := mem_nodes_toY hc
  have h2 : D.toY n y.1 ∈ (NodedSurface.ofNodal (Y n)).nodalPts := ⟨_, h1, Sym2.mem_mk_left _ _⟩
  have h3 : ∀ A : Set (NodedSurface.ofNodal (Y n)).S, A ⊆ B.neg ∪ B.mark ∪ B.pos → D.toY n y.1 ∉ A := fun A hA hx => Set.disjoint_left.1 hB.free_nodal (hA hx) h2
  rcases h with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
  · exact absurd h (h3 _ fun _ hx => Or.inr hx)
  · have h4 : z = D.toY n (partner y).1 := eq_partner_of_mem h1 h.1
    exact Or.inl (h4 ▸ h)
  · exact absurd h (h3 _ fun _ hx => Or.inl (Or.inl hx))
  · have h4 : z = D.toY n (partner y).1 := eq_partner_of_mem h1 ((Sym2.eq_swap (a := D.toY n y.1) (b := z)).symm ▸ h.1 : s(D.toY n y.1, z) ∈ (Y n).nodes)
    exact Or.inr (h4 ▸ h)

theorem exists_pairData_node (hB : B.IsCurveBuilding J) (hΦ : IsProperEmbedding E Φ) (hc : (D.c n).at' y = 0) (hS : 0 ≤ S) (hr : ∀ κ, 0 < rate κ) (hy : D.toY n y.1 ∉ B.punct) {κ κ' : EndKind H} (hκ : κ ∈ K) {c m c' m' : ℝ} {q q' : Q}
    (h : DecaysBoth S C (rate κ) ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ y) (neckModel Φ κ c m q))
    (h' : DecaysBoth S C (rate κ') ((D.c n).at' (partner y) ≠ 0) (neckLen ((D.c n).at' (partner y))) (nodeRead D n B Φ (partner y)) (neckModel Φ κ' c' m' q')) : ∃ ϑ d d', PairData D n B Φ rate S C K y ϑ d d' := by
  have hc' : (D.c n).at' (partner y) = 0 := by rw [(D.c n).at_partner, hc]
  have hy' : D.toY n (partner y).1 ∉ B.punct := fun hx => by
    have h1 := iface_of_mem hB hc' hx
    rw [partner_partner] at h1
    exact hy (h1.elim (fun h => Or.inr (Or.inr ⟨_, h⟩)) fun h => Or.inl (Or.inr ⟨_, h⟩))
  have a1 := fun {x : nodalPts D.X} (hx : (D.c n).at' x = 0) => isHolChart_of_symm (holChart_nodeChartY hx) (fun z hz => (nodeChartY_symm hx hz).1) fun z hz => (nodeChartY_symm hx hz).2
  obtain ⟨rfl, rfl, rfl⟩ := kind_of_notMem hB hΦ (a1 hc) hy (hr _) (form_in_chart hS (fun z hz => (nodeChartY_symm hc hz).2) hc h)
  obtain ⟨rfl, rfl, rfl⟩ := kind_of_notMem hB hΦ (a1 hc') hy' (hr _) (form_in_chart hS (fun z hz => (nodeChartY_symm hc' hz).2) hc' h')
  -- the values are equal
  have h1 : B.IsNode (D.toY n y.1) (D.toY n (partner y).1) := by
    refine ⟨mem_nodes_toY hc, ?_⟩
    rcases hB.floor_node _ _ (mem_nodes_toY hc) with h2 | h2 | h2
    · exact h2
    · exact absurd (Or.inl (Or.inr ⟨_, h2⟩)) hy
    · exact absurd (Or.inr (Or.inr ⟨_, h2⟩)) hy
  obtain ⟨h2, h3⟩ := hB.nodal _ _ h1
  rw [(D.c n).at_partner] at h'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨0, ⟨none, B.a (D.toY n y.1), 0, B.u (D.toY n y.1)⟩, ⟨none, B.a (D.toY n (partner y).1), 0, B.u (D.toY n (partner y).1)⟩, h, h', Or.inl hκ, ⟨h01, h01, h01⟩, rfl, fun _ => ?_, ?_, h3.symm, fun h0 => absurd hc h0, fun _ _ => ⟨hy, hy'⟩, fun _ P h0 => (nomatch h0), fun _ P h0 => (nomatch h0)⟩
  · dsimp only
    rw [← h2]; simp [EndKind.slope]
  · simp

theorem exists_pairData_iface (hB : B.IsCurveBuilding J) (hn : 2 ≤ k) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ : orbits H → Bool → ℝ} {μ₀ : ℝ} (h0 : 0 < μ₀) (hμ : ∀ P b, δ.δ (some P) < μ P b) (hc : (D.c n).at' y = 0) (hS : 0 ≤ S)
    (hy : B.IsIface (D.toY n y.1) (D.toY n (partner y).1)) {κ κ' : EndKind H} (hκ : κ ∈ K) {c m c' m' : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hm' : m' ∈ Icc (0 : ℝ) 1) {q q' : Q}
    (h : DecaysBoth S C (κ.rate μ μ₀) ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ y) (neckModel Φ κ c m q))
    (h' : DecaysBoth S C (κ'.rate μ μ₀) ((D.c n).at' (partner y) ≠ 0) (neckLen ((D.c n).at' (partner y))) (nodeRead D n B Φ (partner y)) (neckModel Φ κ' c' m' q')) : ∃ ϑ d d', PairData D n B Φ (EndKind.rate μ μ₀) S C K y ϑ d d' := by
  have hc' : (D.c n).at' (partner y) = 0 := by rw [(D.c n).at_partner, hc]
  have a1 := fun {x : nodalPts D.X} (hx : (D.c n).at' x = 0) => isHolChart_of_symm (holChart_nodeChartY hx) (fun z hz => (nodeChartY_symm hx hz).1) fun z hz => (nodeChartY_symm hx hz).2
  have hp : D.toY n y.1 ∈ B.posAll := Or.inr ⟨_, hy⟩
  have hp' : D.toY n (partner y).1 ∈ B.negAll := Or.inr ⟨_, hy⟩
  obtain ⟨P, hP⟩ := hB.exists_orbit (Or.inl hp)
  have hP' : B.orbit (D.toY n (partner y).1) = some P := by rw [← hB.orbit_iface _ _ hy, hP]
  have b1 := form_in_chart hS (fun z hz => (nodeChartY_symm hc hz).2) hc h
  have b2 := form_in_chart hS (fun z hz => (nodeChartY_symm hc' hz).2) hc' h'
  obtain rfl := kind_of_mem hB hn hΦ δ (a1 hc) (hB.end_pos _ hp P hP) h0 hμ b1
  obtain rfl := kind_of_mem hB hn hΦ δ (a1 hc') (hB.end_neg _ hp' P hP') h0 hμ b2
  obtain ⟨ϑ, hϑ, e1, r, hr, e2⟩ := exists_angle_iface hB hΦ δ (a1 hc) (a1 hc') hy hμ b1 b2
  rw [(D.c n).at_partner] at h'
  refine ⟨ϑ, ⟨some (P, true), c, m, q⟩, ⟨some (P, false), c', m', q⟩, h, h', Or.inl hκ, ⟨hm, hm', hϑ⟩, rfl, fun h1 => ?_, e1, rfl, fun h0 => absurd hc h0, fun _ h1 => (nomatch h1), fun _ P' h1 => ?_, fun _ P' h1 => ?_⟩
  · rcases h1 with h1 | h1
    · exact absurd hc h1
    · cases h1
  · obtain rfl : P = P' := congrArg Prod.fst (Option.some_injective _ h1)
    refine ⟨hP, hP', hy, r, hr, fun φ φ' h1 h2 h3 h4 h5 h6 => ?_⟩
    have g1 := a1 hc
    have g2 := a1 hc'
    exact angleNum_congr e2 (eventuallyEq_of_symm g1.1 g1.2.1 (fun z hz => (nodeChartY_symm hc hz).1) h3 fun z hz => (h5 z hz).trans (nodeChartY_symm hc hz).2.symm)
      (eventuallyEq_of_symm g2.1 g2.2.1 (fun z hz => (nodeChartY_symm hc' hz).1) h4 fun z hz => (h6 z hz).trans (nodeChartY_symm hc' hz).2.symm)
  · exact absurd (congrArg Prod.snd (Option.some_injective _ h1)) (by simp)

/-- **Every nodal pair of `X`** for one building which has the form of a model at each nodal point. -/
theorem exists_pairData (hB : B.IsCurveBuilding J) (hn : 2 ≤ k) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ : orbits H → Bool → ℝ} {μ₀ : ℝ} (h0 : 0 < μ₀) (hμ : ∀ P b, δ.δ (some P) < μ P b) (hμs : ∀ P b, μ P (!b) = μ P b) (hS : 0 ≤ S)
    (hR : ∀ y : nodalPts D.X, (D.c n).at' y ≠ 0 → 2 * S + 4 ≤ neckLen ((D.c n).at' y))
    (h : ∀ y : nodalPts D.X, ∃ κ ∈ K, ∃ c, ∃ m ∈ Icc (0 : ℝ) 1, ∃ q : Q, DecaysBoth S C (κ.rate μ μ₀) ((D.c n).at' y ≠ 0) (neckLen ((D.c n).at' y)) (nodeRead D n B Φ y) (neckModel Φ κ c m q)) (y : nodalPts D.X) :
    ∃ ϑ d d', PairData D n B Φ (EndKind.rate μ μ₀) S C K y ϑ d d' := by
  obtain ⟨κ, hκ, c, m, hm, q, h1⟩ := h y
  obtain ⟨κ', hκ', c', m', hm', q', h1'⟩ := h (partner y)
  by_cases hc : (D.c n).at' y = 0
  · have hc' : (D.c n).at' (partner y) = 0 := by rw [(D.c n).at_partner, hc]
    by_cases hy : D.toY n y.1 ∈ B.punct
    · rcases iface_of_mem hB hc hy with h2 | h2
      · exact exists_pairData_iface hB hn hΦ δ h0 hμ hc hS h2 hκ hm hm' h1 h1'
      · have e : partner (partner y) = y := partner_partner y
        obtain ⟨ϑ, d, d', h3⟩ := exists_pairData_iface (y := partner y) hB hn hΦ δ h0 hμ hc' hS (by rw [e]; exact h2) hκ' hm' hm h1' (by rw [e]; exact h1)
        exact ⟨ϑ, d', d, e ▸ h3.symm⟩
    · refine exists_pairData_node hB hΦ hc hS (fun κ => ?_) hy hκ h1 h1'
      rcases κ with _ | ⟨P, b⟩
      · exact h0
      · exact (δ.pos _).trans (hμ P b)
  · refine exists_pairData_glued hc hS (hR y hc) (fun κ => ?_) hκ hm h1
    rcases κ with _ | ⟨P, b⟩
    · rfl
    · exact hμs P b

end SFT.Compactness
