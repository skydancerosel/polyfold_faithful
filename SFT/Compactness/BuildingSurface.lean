import SFT.Compactness.SphereRemoval
import SFT.Compactness.BuildingGradient
import SFT.Compactness.MembersBound

/-!
# A holomorphic building as a noded surface with marked points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.1 and 10.2.2.  A connected holomorphic building with ordered points, together with a list `T` of added points, gives a connected noded surface with
marked points, in the order: marked points, negative punctures, positive punctures, added points.  The maps and the `ω`-area are holomorphic maps on this surface.  The statements and the proofs are ours.

* `OrderedBuilding.IsAdded`, **`OrderedBuilding.toNodal`**: the added points and the surface; `connected_quot`: it is connected if there is one genus.
* `OrderedBuilding.special_toNodal`: its special points.  `OrderedBuilding.arithGenus_toNodal`: its genus.
* **`holSeq_toNodal`**: a sequence of buildings of energy at most `Λ` as a sequence of holomorphic maps, `HolSeq`.
* **`LimitOff`**: the limit off the special points: shifts, limits, floors, parameters and orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace OrderedBuilding

/-- The ordered points: marked points, negative punctures, positive punctures, and the added points `T`. -/
def points (F : OrderedBuilding H J) (T : List F.X.S) : List F.X.S := F.marks ++ F.negs ++ F.poss ++ T

/-- **Added points**: distinct points which are neither nodal nor marked nor punctures, on a connected surface; `M` is the number of all ordered points. -/
structure IsAdded (F : OrderedBuilding H J) (T : List F.X.S) (M : ℕ) : Prop where
  connected : ConnectedSpace (Quot fun x y : F.X.S => s(x, y) ∈ F.X.nodes)
  nodup : T.Nodup
  notMem : ∀ x ∈ T, x ∉ F.B.special
  length : (F.points T).length = M

variable {F : OrderedBuilding H J} {T : List F.X.S} {M : ℕ}

theorem mem_points {x : F.X.S} : x ∈ F.points T ↔ (x ∈ F.B.neg ∪ F.B.mark ∪ F.B.pos) ∨ x ∈ T := by
  simp only [points, List.mem_append, F.mem_marks, F.mem_negs, F.mem_poss, mem_union]; tauto

theorem IsAdded.nodup_points (h : F.IsAdded T M) : (F.points T).Nodup := by
  have h1 := F.curve
  have d1 := disjoint_left.1 h1.neg_mark
  have d2 := disjoint_left.1 h1.neg_pos
  have d3 := disjoint_left.1 h1.mark_pos
  simp only [points, List.nodup_append, List.mem_append, F.mem_marks, F.mem_negs, F.mem_poss]
  refine ⟨⟨⟨F.nodup_marks, F.nodup_negs, ?_⟩, F.nodup_poss, ?_⟩, h.nodup, ?_⟩
  · rintro x hx y hy rfl; exact d1 hy hx
  · rintro x (hx | hx) y hy rfl
    exacts [d3 hx hy, d2 hx hy]
  · rintro x hx y hy rfl
    refine h.notMem x hy (Or.inl ?_)
    rcases hx with (hx | hx) | hx
    exacts [Or.inl (Or.inr hx), Or.inl (Or.inl hx), Or.inr hx]

theorem IsAdded.notMem_nodalPts (h : F.IsAdded T M) {x : F.X.S} (hx : x ∈ F.points T) : x ∉ F.X.nodalPts := by
  rcases mem_points.1 hx with h1 | h1
  · exact disjoint_left.1 F.curve.free_nodal h1
  · exact fun h2 => h.notMem x h1 (Or.inr h2)

/-- **The building with the added points as a connected noded surface with marked points.** -/
def toNodal (F : OrderedBuilding H J) {T : List F.X.S} {M : ℕ} (h : F.IsAdded T M) : NodalSurface M where
  S := F.X.S
  j := F.X.j
  marked := ⟨fun i => (F.points T).get (i.cast h.length.symm), fun i i' e => Fin.cast_injective _ (h.nodup_points.injective_get e)⟩
  nodes := F.X.nodes
  finite_nodes := F.X.finite_nodes
  not_diag := F.X.not_diag
  disjoint := F.X.disjoint
  marked_not_nodal i p hp hi := h.notMem_nodalPts (List.get_mem (F.points T) (i.cast h.length.symm)) ⟨p, hp, hi⟩
  connected := h.connected

instance (h : F.IsAdded T M) : MeasurableSpace (F.toNodal h).S := borel _
instance (h : F.IsAdded T M) : BorelSpace (F.toNodal h).S := ⟨rfl⟩

theorem range_marked_toNodal (h : F.IsAdded T M) : range (F.toNodal h).marked = {x : F.X.S | x ∈ F.points T} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact List.get_mem (F.points T) (i.cast h.length.symm)
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show x ∈ F.points T from hx)
    exact ⟨i.cast h.length, hi⟩

/-- **The special points** are those of the building and the added points. -/
theorem mem_special_toNodal (h : F.IsAdded T M) {x : F.X.S} : x ∈ (F.toNodal h).special ↔ x ∈ F.B.special ∨ x ∈ T := by
  have h1 : x ∈ range (F.toNodal h).marked ↔ x ∈ F.points T := by rw [range_marked_toNodal]; rfl
  change x ∈ range (F.toNodal h).marked ∨ x ∈ F.X.nodalPts ↔ (x ∈ F.B.neg ∪ F.B.mark ∪ F.B.pos ∨ x ∈ F.X.nodalPts) ∨ x ∈ T
  rw [h1, mem_points]; tauto

theorem arithGenus_toNodal (h : F.IsAdded T M) {g : ℤ} (hg : F.X.genera = {g}) : (F.toNodal h).arithGenus = g := by
  let Z : NodalSurface 0 := { F.toNodal h with marked := ⟨Fin.elim0, fun i => i.elim0⟩, marked_not_nodal := fun i => i.elim0 }
  have h1 : F.X.genera = {Z.arithGenus} := genera_ofNodal Z
  exact (Multiset.singleton_inj.1 (hg.symm.trans h1)).symm

/-- The area measure on the surface with the added points. -/
def areaOn (F : OrderedBuilding H J) {T : List F.X.S} {M : ℕ} (h : F.IsAdded T M) : Measure (F.toNodal h).S :=
  let _ : MeasurableSpace F.X.S := borel _
  have _ : BorelSpace F.X.S := ⟨rfl⟩
  F.B.areaMeasure

end OrderedBuilding

/-- A noded surface with one genus is connected. -/
theorem connected_quot {X : NodedSurface} {g : ℤ} (h : X.genera = {g}) : ConnectedSpace (Quot fun x y : X.S => s(x, y) ∈ X.nodes) := by
  obtain ⟨Z, rfl⟩ := exists_ofNodal_eq (X := X) (by rw [h]; rfl)
  exact Z.connected

namespace Compactness

/-- **The `λ`-energy of a part of one floor is at most the energy of the building.** -/
theorem lintegral_gradDens_floor_le {X : NodedSurface} {B : BuildingData H X} (h : B.IsCurveBuilding J) (hn : 2 ≤ n) (hH : H.IsNondegenerate) {Λ : ℝ} (hΛ : B.EnergyLE Λ) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {A : Set ℂ} (hA : MeasurableSet A)
    (ht : A ⊆ φ.target) (hp : ∀ z ∈ A, φ.symm z ∉ B.punct) {i : ℕ} (hi : ∀ z ∈ A, B.floor (φ.symm z) = i) {f : ℝ → ℝ} (hf : IsEnergyDensity f) :
    ∫⁻ z in A, ENNReal.ofReal (gradDens f (fun z => B.a (φ.symm z)) z) ≤ ENNReal.ofReal Λ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  obtain ⟨δ⟩ := exists_weightSequence J hH
  have hne : Nonempty X.S := ⟨φ.symm z₀⟩
  let _ : MeasurableSpace X.conn.S := borel X.conn.S
  have _ : BorelSpace X.conn.S := ⟨rfl⟩
  set W : Set X.S := {x | B.floor x = i} with hW
  have hWc : IsClopen W := h.floor_const.isClopen_fiber i
  set O : Set ℂ := φ.target ∩ φ.symm ⁻¹' (B.punctᶜ ∩ W) with hO
  have hOo : IsOpen O := φ.isOpen_inter_preimage_symm (h.finite_punct.isClosed.isOpen_compl.inter hWc.isOpen)
  have hAO : A ⊆ O := fun z hz => ⟨ht hz, hp z hz, hi z hz⟩
  set σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := W.indicator (lamDens H.lam f B.a B.u) with hσ
  have e1 : ∀ (x : X.S) (a : E2), σ x a a = 0 := fun x a => by
    by_cases hx : x ∈ W
    · rw [hσ, indicator_of_mem hx, lamDens_self]
    · rw [hσ, indicator_of_notMem hx]; rfl
  have e2 : ∀ z ∉ B.punct, ∀ v : E2, 0 ≤ σ z v (X.j.J z v) := fun z hz v => by
    by_cases hx : z ∈ W
    · rw [hσ, indicator_of_mem hx]; exact lamDens_nonneg hf.nonneg (h.hol z hz v)
    · rw [hσ, indicator_of_notMem hx]; exact le_rfl
  have h2 : X.surfaceIntegral σ ≤ Λ := by
    have h3 := hΛ i (hi z₀ hz₀ ▸ h.floor_le _) f hf
    have h4 : 0 ≤ X.surfaceIntegral (pullOm H.om B.u) := surfaceIntegral_nonneg (X := X.conn) (N := B.punct) (fun _ a => pullOm_self a) h.finite_punct fun z hz v => om_nonneg_of_hol (h.hol z hz v)
    linarith
  have h5 : formMeasure X.conn σ univ ≤ ENNReal.ofReal Λ :=
    (formMeasure_univ (X := X.conn) e1 h.finite_punct e2 (h.surfIntegrable_lamDens hn δ hf hWc)).trans_le (ENNReal.ofReal_le_ofReal h2)
  have hcur : IsPlaneCurve J O (fun z => B.a (φ.symm z)) fun z => B.u (φ.symm z) := CylHol.isPlaneCurve hφ inter_subset_left fun z hz => h.cylHol hz.2.1
  have hd : ∀ z ∈ O, dens σ φ z = gradDens f (fun z => B.a (φ.symm z)) z := fun z hz => by
    have k1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z := (hφ.smooth_symm z hz.1).mdifferentiableAt (by simp)
    have k2 := (h.smooth_a _ hz.2.1).mdifferentiableAt (by simp)
    have k3 := (h.smooth_u _ hz.2.1).mdifferentiableAt (by simp)
    have k4 : ∀ v : ℂ, dReal B.a (φ.symm z) (dInv φ z v) = fderiv ℝ (fun z => B.a (φ.symm z)) z v := fun v => by
      have k5 : HasFDerivAt (fun z => B.a (φ.symm z)) ((dReal B.a (φ.symm z)).comp (dInv φ z)) z := (k2.hasMFDerivAt.comp z k1.hasMFDerivAt).hasFDerivAt
      have k6 : fderiv ℝ (fun z => B.a (φ.symm z)) z = (dReal B.a (φ.symm z)).comp (dInv φ z) := HasFDerivAt.fderiv k5
      rw [k6]; rfl
    have k7 : ∀ v : ℂ, pullLam H.lam B.u (φ.symm z) (dInv φ z v) = H.lam (B.u (φ.symm z)) ![dQ E (fun z => B.u (φ.symm z)) z v] := fun v => by
      have k8 : dQ E (fun z => B.u (φ.symm z)) z = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) B.u (φ.symm z) : E2 →L[ℝ] E).comp (dInv φ z) := (k3.hasMFDerivAt.comp z k1.hasMFDerivAt).mfderiv
      rw [k8]; exact oneL_apply _ _
    have k9 : σ (φ.symm z) = lamDens H.lam f B.a B.u (φ.symm z) := indicator_of_mem hz.2.2 _
    rw [dens, k9, lamDens_apply, k4, k4, k7, k7, gradDens, ← hcur.lam_eq hz]
  have hc : ContinuousOn (dens σ φ) A := ((hcur.continuousOn_gradDens hOo hf.smooth.continuous).congr hd).mono hAO
  have h6 := formMeasure_image (X := X.conn) (σ := σ) e1 h.finite_punct e2 hφ hA ht (hc.aemeasurable hA)
  refine le_trans (le_of_eq ?_) ((h6.symm.trans_le (measure_mono (subset_univ _))).trans h5)
  refine setLIntegral_congr_fun hA fun z hz => ?_
  exact congrArg ENNReal.ofReal ((congrArg abs (hd z (hAO hz))).trans (abs_of_nonneg (mul_nonneg (hf.nonneg _) (by positivity)))).symm

/-- **A sequence of buildings as a sequence of holomorphic maps.**  A set in the domain of a coordinate may meet each of the at most `N + 1` floors, so the bound for its energy is `(N + 1) Λ`. -/
theorem holSeq_toNodal (hn : 2 ≤ n) (hH : H.IsNondegenerate) {F : ℕ → OrderedBuilding H J} {Λ : ℝ} (hΛ : ∀ i, (F i).B.EnergyLE Λ) {N : ℕ} (hN : ∀ i, (F i).B.top ≤ N) {T : ∀ i, List (F i).X.S} {M : ℕ} (hT : ∀ i, (F i).IsAdded (T i) M) :
    HolSeq J (fun i => (F i).toNodal (hT i)) (fun i => (F i).B.a) (fun i => (F i).B.u) (fun i => (F i).areaOn (hT i)) ((N + 1) * Λ) where
  hol i y hy := (F i).curve.cylHol fun h => hy (((F i).mem_special_toNodal (hT i)).2 (Or.inl (BuildingData.punct_subset_special h)))
  area i φ hφ A hA hAt _ := by
    let _ : MeasurableSpace (F i).X.S := borel _
    have _ : BorelSpace (F i).X.S := ⟨rfl⟩
    exact (F i).curve.areaMeasure_image (φ := φ) hφ hA hAt
  energy i φ hφ A hA hAt hd f hf := by
    have hB := (F i).curve
    let φ' : OpenPartialHomeomorph (F i).X.S ℂ := φ
    have hφ' : HolChart (F i).X.j φ' := hφ
    set P : ℕ → Set ℂ := fun j => A ∩ (φ'.target ∩ φ'.symm ⁻¹' {x | (F i).B.floor x = j}) with hP
    have hPm : ∀ j, MeasurableSet (P j) := fun j => hA.inter (φ'.isOpen_inter_preimage_symm (hB.floor_const.isClopen_fiber j).isOpen).measurableSet
    have hcov : A ⊆ ⋃ j ∈ Finset.range (N + 1), P j := fun z hz => mem_iUnion₂.2 ⟨(F i).B.floor (φ'.symm z), Finset.mem_range.2 (Nat.lt_succ_of_le ((hB.floor_le _).trans (hN i))), hz, hAt hz, rfl⟩
    have hp : ∀ z ∈ A, φ'.symm z ∉ (F i).B.punct := fun z hz h => disjoint_left.1 hd ⟨z, hz, rfl⟩ (((F i).mem_special_toNodal (hT i)).2 (Or.inl (BuildingData.punct_subset_special h)))
    have h1 : ∀ j, ∫⁻ z in P j, ENNReal.ofReal (gradDens f (fun z => (F i).B.a (φ'.symm z)) z) ≤ ENNReal.ofReal Λ := fun j =>
      lintegral_gradDens_floor_le hB hn hH (hΛ i) hφ' (hPm j) (fun z hz => hAt hz.1) (fun z hz => hp z hz.1) (fun z hz => hz.2.2) hf
    calc ∫⁻ z in A, ENNReal.ofReal (gradDens f (fun z => (F i).B.a (φ'.symm z)) z) ≤ ∫⁻ z in ⋃ j ∈ Finset.range (N + 1), P j, ENNReal.ofReal (gradDens f (fun z => (F i).B.a (φ'.symm z)) z) := lintegral_mono_set hcov
      _ ≤ ∑ j ∈ Finset.range (N + 1), ∫⁻ z in P j, ENNReal.ofReal (gradDens f (fun z => (F i).B.a (φ'.symm z)) z) := (lintegral_biUnion_finset (fun j _ j' _ hne => disjoint_left.2 fun z hz hz' => hne (hz.2.2.symm.trans hz'.2.2)) (fun j _ => hPm j) _).le
      _ ≤ ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal Λ := Finset.sum_le_sum fun j _ => h1 j
      _ = ENNReal.ofReal ((N + 1) * Λ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Nat.cast_succ, ENNReal.ofReal_natCast]

/-- **The limit off the special points**, [BEHWZ], 10.2.2: on each component of `D.X` the maps converge after a shift, with all derivatives, to a holomorphic map `(a₀, u₀)`; the floors `fl` do not depend on the index, a nodal pair is glued for all indices or for none, and the orbits at the marked points do not depend on the index (`none` if the point is not a puncture). -/
structure LimitOff (F : ℕ → OrderedBuilding H J) {T : ∀ i, List (F i).X.S} {M : ℕ} (hT : ∀ i, (F i).IsAdded (T i) M) (D : GluedSeq fun i => (F i).toNodal (hT i)) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q)
    (fl : D.X.S → ℕ) (orb : Fin M → OrbitsStar H) : Prop where
  shift : ∀ i, IsLocallyConstant (σ i)
  conv_a : ∀ p ∉ D.X.special, SmoothConvAt E2 ℝ atTop (fun i q => (F i).B.a (D.toY i q) - σ i q) a₀ p
  conv_u : ∀ p ∉ D.X.special, SmoothConvAt E2 E atTop (fun i q => (F i).B.u (D.toY i q)) u₀ p
  hol : ∀ p ∉ D.X.special, CylHol J.Jtilde D.X.j a₀ u₀ p
  floor_const : IsLocallyConstant fl
  floor : ∀ p ∉ nodalPts D.X, ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, (F z.1).B.floor (D.toY z.1 z.2) = fl z.2
  par : ∀ x, (∀ i, (D.c i).at' x = 0) ∨ ∀ i, (D.c i).at' x ≠ 0
  orbit : ∀ i m, (F i).B.orbit (((F i).toNodal (hT i)).marked m) = orb m

end Compactness

end SFT
