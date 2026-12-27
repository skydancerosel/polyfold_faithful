import SFT.Building.AreaZeroComponent
import SFT.Building.PubBuilding

/-!
# Stability of holomorphic buildings by constant components and orbit cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

In 7.1 a holomorphic building is stable if each constant component is stable, and if on each level there is a component which is not a trivial cylinder; trivial cylinders are the maps `(s, t) ↦ (T s + c, γ(k t))` of a sphere with two punctures and no
other special points. In Definition 3.2 of the lectures the stability is a condition on the `ω`-area, and trivial cylinders are defined up to homotopy. For holomorphic maps the two conditions agree.

* `IsCurveBuilding`: the conditions of `IsPubBuilding` without the stability. `IsPubBuilding.isCurveBuilding`: every holomorphic building is an example.
* `IsConstOn`, `IsVertCyl`: constant components and orbit cylinders.
* **`IsCurveBuilding.const_or_cyl`**: on a component which is not stable and has area `0` the map is constant, or the component is an orbit cylinder.
* **`IsCurveBuilding.isTrivialCyl_iff`**: the trivial cylinders are the orbit cylinders.
* **`isPubBuilding_iff_stab`**: the two definitions of stability agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Orbit SFT.Filler

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Cylindrical coordinates -/

/-- **The homeomorphism `(-1, 1) × S¹ → C ∖ {z, z'}`** in given coordinates of a sphere with two punctures. -/
theorem NodedSurface.IsCylCoord.exists_homeo {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord z z' φ φ') :
    ∃ (ι : Ioo (-1 : ℝ) 1 → ℝ) (g : (Ioo (-1 : ℝ) 1 × S¹) ≃ₜ ↥(connectedComponent z \ {z, z'})), (∀ r (t : ℝ), (g (r, (t : S¹)) : X.S) = X.polar φ (ι r, t)) ∧
      Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[<] 1)) (𝓝 z) ∧ Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[>] (-1))) (𝓝 z') := by
  obtain ⟨ι⟩ : Nonempty (Ioo (-1 : ℝ) 1 ≃o ℝ) := ⟨(orderIsoIooNegOneOne ℝ).symm⟩
  have ht : ∀ w : ℂ, w ∈ φ.target := fun w => hc.target ▸ mem_univ w
  have ht' : ∀ w : ℂ, w ∈ φ'.target := fun w => hc.target' ▸ mem_univ w
  have htop : Tendsto (fun q : Ioo (-1 : ℝ) 1 × S¹ => ι q.1) (comap (fun q => (q.1 : ℝ)) (𝓝[<] 1)) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h1 : Ioo ((ι.symm M : Ioo (-1 : ℝ) 1) : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (ι.symm M).2.2
    filter_upwards [preimage_mem_comap h1] with q hq
    exact ι.symm_apply_le.1 (le_of_lt hq.1)
  have hbot : Tendsto (fun q : Ioo (-1 : ℝ) 1 × S¹ => ι q.1) (comap (fun q => (q.1 : ℝ)) (𝓝[>] (-1))) atBot := by
    refine tendsto_atBot.2 fun M => ?_
    have h1 : Ioo (-1 : ℝ) ((ι.symm M : Ioo (-1 : ℝ) 1) : ℝ) ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (ι.symm M).2.1
    filter_upwards [preimage_mem_comap h1] with q hq
    exact ι.le_symm_apply.1 (le_of_lt hq.2)
  have hmem : ∀ w : {w : ℂ // w ≠ 0}, φ.symm w.1 ∈ connectedComponent z \ {z, z'} := fun w => by
    have h5 : φ.symm w.1 ∈ φ.source := φ.map_target (ht _)
    rw [hc.source] at h5
    refine ⟨h5.1, ?_⟩
    rintro (h6 | h6)
    · refine w.2 ?_
      rw [← φ.right_inv (ht w.1), h6]; exact hc.pos.2.1
    · exact h5.2 h6
  let e : {w : ℂ // w ≠ 0} ≃ₜ ↥(connectedComponent z \ {z, z'}) :=
    { toFun := fun w => ⟨φ.symm w.1, hmem w⟩
      invFun := fun y => ⟨φ y.1, fun h0 => y.2.2 (Or.inl (φ.injOn (hc.source ▸ ⟨y.2.1, fun h => y.2.2 (Or.inr h)⟩) hc.pos.1 (h0.trans hc.pos.2.1.symm)))⟩
      left_inv := fun w => Subtype.ext (φ.right_inv (ht _))
      right_inv := fun y => Subtype.ext (φ.left_inv (hc.source ▸ ⟨y.2.1, fun h => y.2.2 (Or.inr h)⟩))
      continuous_toFun := (φ.continuousOn_symm.comp_continuous continuous_subtype_val fun w => ht _).subtype_mk hmem
      continuous_invFun := (φ.continuousOn.comp_continuous continuous_subtype_val fun y => hc.source ▸ ⟨y.2.1, fun h => y.2.2 (Or.inr h)⟩).subtype_mk _ }
  have hz0 : Tendsto φ.symm (𝓝 0) (𝓝 z) := by
    have h5 := (φ.continuousAt_symm (ht 0)).tendsto
    rwa [← hc.pos.2.1, φ.left_inv hc.pos.1, hc.pos.2.1] at h5
  have hz0' : Tendsto φ'.symm (𝓝 0) (𝓝 z') := by
    have h5 := (φ'.continuousAt_symm (ht' 0)).tendsto
    rwa [← hc.neg.2.1, φ'.left_inv hc.neg.1, hc.neg.2.1] at h5
  refine ⟨ι, (ι.toHomeomorph.prodCongr (Homeomorph.refl S¹)).trans (cylHomeo.trans e), fun r t => congrArg φ.symm (cylMap_coe (ι r) t), ?_, ?_⟩
  · exact hz0.comp (tendsto_cylMap_top (f := fun q : Ioo (-1 : ℝ) 1 × S¹ => (ι q.1, q.2)) htop)
  · refine Tendsto.congr (fun p => ?_) (hz0'.comp (tendsto_cylMap_top (f := fun q : Ioo (-1 : ℝ) 1 × S¹ => (-ι q.1, -q.2)) (tendsto_neg_atBot_atTop.comp hbot)))
    refine (hc.inv _ (cylMap_ne_zero _)).trans (congrArg φ.symm ?_)
    rw [inv_cylMap, neg_neg, neg_neg]; rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- `u^*ω = 0` as a form. -/
theorem IsVert.pullOm_eq_zero {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {y : X.S} (h : IsVert J X a u y) : pullOm H.om u y = 0 := by
  have key : ∀ (r : ℝ) (x : E), twoL E (H.om (u y)) (r • H.reeb (u y)) x = 0 := fun r x => by rw [map_smul, _root_.smul_apply, twoL_apply, H.om_reeb, smul_zero]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => (pullOm_apply _ _).trans ?_
  exact (congrArg (fun q : E => twoL E (H.om (u y)) q ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) w)) (h.du v)).trans (key _ _)

namespace BuildingData

variable {X : NodedSurface} (B : BuildingData H X)

/-! ## 2. Definitions -/

/-- **Holomorphic buildings without the condition of stability**: the conditions of `IsPubBuilding` except the last two. -/
structure IsCurveBuilding (J : H.CompatibleJ) : Prop where
  finite_neg : B.neg.Finite
  finite_mark : B.mark.Finite
  finite_pos : B.pos.Finite
  neg_mark : Disjoint B.neg B.mark
  neg_pos : Disjoint B.neg B.pos
  mark_pos : Disjoint B.mark B.pos
  free_nodal : Disjoint (B.neg ∪ B.mark ∪ B.pos) X.nodalPts
  floor_const : IsLocallyConstant B.floor
  floor_le : ∀ x, B.floor x ≤ B.top
  floor_node : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x
  floor_neg : ∀ x ∈ B.neg, B.floor x = 0
  floor_pos : ∀ x ∈ B.pos, B.floor x = B.top
  orbit_none : ∀ x, B.orbit x = none ↔ x ∉ B.punct
  orbit_iface : ∀ z z', B.IsIface z z' → B.orbit z = B.orbit z'
  smooth_a : ∀ x ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ B.a x
  smooth_u : ∀ x ∉ B.punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ B.u x
  hol : ∀ x ∉ B.punct, ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)
  nodal : ∀ x y, B.IsNode x y → B.a x = B.a y ∧ B.u x = B.u y
  end_pos : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → PubEnd X H true P.1 B.a B.u z
  end_neg : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → PubEnd X H false P.1 B.a B.u z
  angle_iface : ∀ z z', B.IsIface z z' → X.IsAngle z z' (B.angle z z')
  angle_empty : ∀ z z', ¬ B.IsIface z z' → B.angle z z' = ∅
  angle_match : ∀ z z', ∀ v ∈ B.angle z z', ∃ q, X.IsDirLimit B.u z v.1 q ∧ X.IsDirLimit B.u z' v.2 q

/-- The component of `x` has no punctures, and `(a, u)` is constant on it. -/
def IsConstOn (x : X.S) : Prop := ∀ y ∈ connectedComponent x, y ∉ B.punct ∧ B.a y = B.a x ∧ B.u y = B.u x

/-- **The component of `x` is a trivial cylinder in the sense of 7.1**: a sphere, whose special points are one positive puncture `z` and one negative puncture `z'`, and the map is `(s, t) ↦ (T s + c, γ(k t))` in coordinates `e^{-2π(s+it)}` of the
sphere without `z'`. Components of higher genus, coverings of orbit cylinders with branch points, and cylinders with a marked or nodal point are excluded. -/
def IsVertCyl (x : X.S) : Prop :=
  SimplyConnectedSpace (connectedComponent x) ∧ ∃ z ∈ B.posAll, ∃ z' ∈ B.negAll, B.special ∩ connectedComponent x = {z, z'} ∧ B.IsOrbitCyl z z'

variable {B}

/-- **Every holomorphic building satisfies the conditions `IsCurveBuilding`.** -/
theorem IsPubBuilding.isCurveBuilding (h : B.IsPubBuilding J) : B.IsCurveBuilding J :=
  { h with }

namespace IsCurveBuilding

variable (h : B.IsCurveBuilding J)

theorem isPubBuilding (h : B.IsCurveBuilding J) (h1 : ∀ x, ¬ B.IsTrivialCyl x → B.IsUnstable x → 0 < B.area x) (h2 : ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ B.IsTrivialCyl x) : B.IsPubBuilding J :=
  { h with stable := h1, nontrivial := h2 }

include h

theorem finite_special : B.special.Finite := ((h.finite_neg.union h.finite_mark).union h.finite_pos).union X.finite_nodalPts

theorem finite_punct : B.punct.Finite := h.finite_special.subset punct_subset_special

theorem cylHol {x : X.S} (hx : x ∉ B.punct) : CylHol J.Jtilde X.j B.a B.u x := ⟨h.smooth_a x hx, h.smooth_u x hx, h.hol x hx⟩

theorem eventually_cylHol (x : X.S) : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j B.a B.u y := (eventually_notMem h.finite_punct x).mono fun _ hy => h.cylHol hy

theorem exists_orbit {z : X.S} (hz : z ∈ B.punct) : ∃ P, B.orbit z = some P := Option.ne_none_iff_exists'.1 fun h' => (h.orbit_none z).1 h' hz

/-- The exponential class at a positive puncture. -/
theorem hasEnd_pos (hn : 2 ≤ n) (δ : WeightSequence J) {z : X.S} (hz : z ∈ B.posAll) {P : orbits H} (hP : B.orbit z = some P) : X.HasEnd 3 ((δ.δ 0).δ (some P)) 1 P.1 B.a B.u z := by
  have h1 := (h.end_pos z hz P hP).hasEnd (J := J) hn P.2 (h.eventually_cylHol z) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)
  rwa [sgn_true] at h1

/-- The exponential class at a negative puncture. -/
theorem hasEnd_neg (hn : 2 ≤ n) (δ : WeightSequence J) {z : X.S} (hz : z ∈ B.negAll) {P : orbits H} (hP : B.orbit z = some P) : X.HasEnd 3 ((δ.δ 0).δ (some P)) (-1) P.1 B.a B.u z := by
  have h1 := (h.end_neg z hz P hP).hasEnd (J := J) hn P.2 (h.eventually_cylHol z) ((δ.δ 0).admissible P) ((δ.δ 0).lt _)
  rwa [sgn_false] at h1

theorem isEndMap (hn : 2 ≤ n) (δ : WeightSequence J) : IsEndMap H X 3 B.punct X.nodalPts B.u where
  finite_P := h.finite_punct
  finite_N := X.finite_nodalPts
  smooth x hx _ := (h.smooth_u x hx).of_le (by simp)
  node x hx _ := ⟨(h.smooth_u x hx).continuousAt, 1, one_pos,
    isClassNear_of_smooth (Filter.Eventually.mono (h.finite_punct.isClosed.isOpen_compl.mem_nhds hx) h.smooth_u) zero_le_one (by linarith [Real.pi_gt_three])⟩
  ends x hx := by
    obtain ⟨P, hP⟩ := h.exists_orbit hx
    have ha := (h.eventually_cylHol x).mono fun y hy => hy.smooth_a.continuousAt
    rcases hx with hx | hx
    · exact ⟨1, _, P.1, B.a, Or.inl rfl, (δ.δ 0).pos _, P.2, ha, h.hasEnd_pos hn δ hx hP⟩
    · exact ⟨-1, _, P.1, B.a, Or.inr rfl, (δ.δ 0).pos _, P.2, ha, h.hasEnd_neg hn δ hx hP⟩

/-- `u^*ω = 0` on a component of area `0`. -/
theorem isVert (hn : 2 ≤ n) (δ : WeightSequence J) {x : X.S} (h0 : B.area x = 0) {y : X.S} (hy : y ∈ connectedComponent x) (hyP : y ∉ B.punct) : IsVert J X B.a B.u y := by
  refine ⟨h.cylHol hyP, fun v => ?_⟩
  by_contra hv
  exact (BuildingData.area_pos h.finite_punct (fun _ => h.cylHol) ((h.isEndMap hn δ).integrable le_rfl) hy hyP hv).ne' h0

/-- A puncture is not positive and negative. -/
theorem pos_ne_neg (hn : 2 ≤ n) (δ : WeightSequence J) {z z' : X.S} (hz : z ∈ B.posAll) (hz' : z' ∈ B.negAll) : z ≠ z' := by
  rintro rfl
  obtain ⟨P, hP⟩ := h.exists_orbit (Or.inl hz)
  have hv := h.eventually_cylHol z
  have h1 := (NodedSurface.HasEnd.unique le_rfl ((δ.δ 0).pos _).le ((δ.δ 0).lt _) ((δ.δ 0).pos _).le ((δ.δ 0).lt _) (Or.inl rfl) (Or.inr rfl) (hv.mono fun y hy => hy.smooth_a.continuousAt) (hv.mono fun y hy => hy.smooth_u.continuousAt)
    (h.hasEnd_pos hn δ hz hP) (h.hasEnd_neg hn δ hz' hP)).1
  norm_num at h1

/-! ## 3. Components of area zero -/

/-- **A component which is not stable and has area `0`** is constant or an orbit cylinder. -/
theorem const_or_cyl (hn : 2 ≤ n) (δ : WeightSequence J) {x : X.S} (hu : B.IsUnstable x) (h0 : B.area x = 0) : B.IsConstOn x ∨ B.IsVertCyl x := by
  have hv := fun y (hy : y ∈ connectedComponent x) (hyP : y ∉ B.punct) => h.isVert hn δ h0 hy hyP
  have hlim : ∀ {z : X.S} {ε : ℝ} {P : orbits H}, IsEndSign ε → X.HasEnd 3 ((δ.δ 0).δ (some P)) ε P.1 B.a B.u z → Tendsto (fun y => ε * B.a y) (𝓝[≠] z) atTop := fun {z ε P} hε hE =>
    tendsto_atTop_of_hasEnd hε le_rfl ((δ.δ 0).pos _).le ((h.eventually_cylHol z).mono fun y hy => hy.smooth_a.continuousAt) ((h.eventually_cylHol z).mono fun y hy => hy.smooth_u.continuousAt) hE
  by_cases hp : ∃ z ∈ connectedComponent x, z ∈ B.posAll
  swap
  · refine Or.inl (const_of_isVert h.finite_punct hv one_ne_zero fun z hz hzP => ?_)
    have hz' : z ∈ B.negAll := hzP.resolve_left fun h' => hp ⟨z, hz, h'⟩
    obtain ⟨P, hP⟩ := h.exists_orbit hzP
    exact (tendsto_neg_atTop_atBot.comp (hlim (Or.inr rfl) (h.hasEnd_neg hn δ hz' hP))).congr fun y => by simp
  by_cases hq : ∃ z ∈ connectedComponent x, z ∈ B.negAll
  swap
  · refine Or.inl (const_of_isVert h.finite_punct hv (neg_ne_zero.2 one_ne_zero) fun z hz hzP => ?_)
    have hz' : z ∈ B.posAll := hzP.resolve_right fun h' => hq ⟨z, hz, h'⟩
    obtain ⟨P, hP⟩ := h.exists_orbit hzP
    exact (tendsto_neg_atTop_atBot.comp (hlim (Or.inl rfl) (h.hasEnd_pos hn δ hz' hP))).congr fun y => by simp
  obtain ⟨z, hz, hzp⟩ := hp
  obtain ⟨z', hz', hzn⟩ := hq
  have hne := h.pos_ne_neg hn δ hzp hzn
  have hsub : ({z, z'} : Set X.S) ⊆ B.special ∩ connectedComponent x := by
    rintro _ (rfl | rfl)
    exacts [⟨punct_subset_special (Or.inl hzp), hz⟩, ⟨punct_subset_special (Or.inr hzn), hz'⟩]
  rcases hu with ⟨hs, hc⟩ | ⟨-, hc⟩
  swap
  · exact absurd (hsub (Or.inl rfl)) (by rw [hc]; exact notMem_empty z)
  have hsp : B.special ∩ connectedComponent x = {z, z'} := (eq_of_subset_of_ncard_le hsub (by rwa [ncard_pair hne]) (h.finite_special.inter_of_left _)).symm
  have hC : connectedComponent z = connectedComponent x := (connectedComponent_eq hz).symm
  obtain ⟨P, hP⟩ := h.exists_orbit (Or.inl hzp)
  obtain ⟨P', hP'⟩ := h.exists_orbit (Or.inr hzn)
  obtain ⟨φ, φ', hc, γ, hγ, c, hf⟩ := cyl_of_isVert (J := J) (by rw [hC]; exact hs) (by rw [hC]; exact hz') hne (fun y hy h1 h2 => hv y (hC ▸ hy) fun hyP => by
      have h3 : y ∈ B.special ∩ connectedComponent x := ⟨punct_subset_special hyP, hC ▸ hy⟩
      rw [hsp] at h3
      exact h3.elim h1 h2) ((δ.δ 0).pos _) ((δ.δ 0).lt _) ((δ.δ 0).pos _) ((δ.δ 0).lt _) (h.hasEnd_pos hn δ hzp hP) (h.hasEnd_neg hn δ hzn hP')
  exact Or.inr ⟨hs, z, hzp, z', hzn, hsp, φ, φ', hc, P, hP, γ, hγ, c, hf⟩

/-- **An orbit cylinder is a trivial cylinder.** -/
theorem isTrivialCyl_of_isVertCyl (hn : 2 ≤ n) (δ : WeightSequence J) {x : X.S} (hx : B.IsVertCyl x) : B.IsTrivialCyl x := by
  obtain ⟨hs, z, hz, z', hz', hsp, ho⟩ := hx
  have hzC : z ∈ connectedComponent x := (hsp.symm.subset (Or.inl rfl)).2
  have hC : connectedComponent z = connectedComponent x := (connectedComponent_eq hzC).symm
  obtain ⟨P₁, hP₁⟩ := h.exists_orbit (Or.inl hz)
  obtain ⟨P', hP'⟩ := h.exists_orbit (Or.inr hz')
  obtain ⟨φ, φ', hc, P, hP, γ, hγ, c, hf⟩ := id ho
  obtain rfl : P = P₁ := Option.some_injective _ (hP.symm.trans hP₁)
  -- the orbits agree
  have hoo : B.orbit z' = some P := by
    have v1 := h.eventually_cylHol z
    have v2 := h.eventually_cylHol z'
    obtain ⟨c₁, γ₁, hγ₁, r1⟩ := (h.hasEnd_pos hn δ hz hP).read (Or.inl rfl) (by norm_num) ((δ.δ 0).pos _).le ((δ.δ 0).lt _) (v1.mono fun y hy => hy.smooth_a.continuousAt) (v1.mono fun y hy => hy.smooth_u.continuousAt) hc.pos
    obtain ⟨c₂, γ₂, hγ₂, r2⟩ := (h.hasEnd_neg hn δ hz' hP').read (Or.inr rfl) (by norm_num) ((δ.δ 0).pos _).le ((δ.δ 0).lt _) (v2.mono fun y hy => hy.smooth_a.continuousAt) (v2.mono fun y hy => hy.smooth_u.continuousAt) hc.neg
    rw [hP', Subtype.ext (ho.const_eq hc hc.pos hc.neg le_rfl le_rfl hγ₁ hγ₂ r1 r2).1]
  obtain ⟨ι, g, hg, g1, g2⟩ := hc.exists_homeo
  refine ⟨hs, z, hz, z', hz', h.pos_ne_neg hn δ hz hz', hsp, hP.trans hoo.symm, P, hP, γ, hγ, ?_⟩
  rw [← hC]
  refine ⟨g, fun q => γ.1 (P.1.k • q.2.2), 0, 0, g1, g2, ((continuous_embeddedLoop γ).comp ((continuous_nsmul P.1.k).comp (continuous_snd.comp continuous_snd))).continuousOn, ?_, fun _ => rfl, fun τ _ t => ⟨by simp, by simp⟩⟩
  rintro ⟨r, t⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine Eq.trans ?_ ((congrArg B.u (hg r t)).trans (hf _).2).symm
  change γ.1 (P.1.k • (t : S¹)) = _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- **The trivial cylinders of a holomorphic building are the orbit cylinders.** -/
theorem isTrivialCyl_iff (hn : 2 ≤ n) (δ : WeightSequence J) {x : X.S} : B.IsTrivialCyl x ↔ B.IsVertCyl x := by
  refine ⟨fun ht => ?_, h.isTrivialCyl_of_isVertCyl hn δ⟩
  have h0 : B.area x = 0 := BuildingData.area_eq_zero_of_isTrivialCyl le_rfl (h.isEndMap hn δ) ht
  obtain ⟨hs, z, hz, z', hz', hne, hsp, -⟩ := ht
  refine (h.const_or_cyl hn δ (Or.inl ⟨hs, by rw [hsp, ncard_pair hne]⟩) h0).resolve_left fun hc => ?_
  exact (hc z (hsp.symm.subset (Or.inl rfl)).2).1 (Or.inl hz)

end IsCurveBuilding

/-- The area of a constant component is `0`. -/
theorem IsConstOn.area_eq_zero {x : X.S} (h : B.IsConstOn x) : B.area x = 0 := by
  have hloc : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  refine (surfaceIntegral_congr finite_empty (τ := fun _ => 0) fun y _ => ?_).trans (by simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral])
  by_cases hy : y ∈ connectedComponent x
  · rw [indicator_of_mem hy]
    have h2 : B.u =ᶠ[𝓝 y] fun _ => B.u x := by
      filter_upwards [isOpen_connectedComponent.mem_nhds hy] with w hw using (h w hw).2.2
    exact pullOm_eq_zero (om := H.om) (u := B.u) (h2.mfderiv_eq.trans mfderiv_const)
  · exact indicator_of_notMem hy _

/-- **Stability by constant components and orbit cylinders**: a holomorphic building is stable if and only if every component on which the map is constant is stable, and on each floor there is a component which is not an orbit cylinder. -/
theorem isPubBuilding_iff_stab (hn : 2 ≤ n) (δ : WeightSequence J) :
    B.IsPubBuilding J ↔ B.IsCurveBuilding J ∧ (∀ x, B.IsUnstable x → ¬ B.IsConstOn x) ∧ ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ B.IsVertCyl x := by
  constructor
  · intro h
    have hc := h.isCurveBuilding
    refine ⟨hc, fun x hu hx => ?_, fun i hi => (h.nontrivial i hi).imp fun x hx => ⟨hx.1, fun hv => hx.2 ((hc.isTrivialCyl_iff hn δ).2 hv)⟩⟩
    refine (h.stable x (fun ht => ?_) hu).ne' hx.area_eq_zero
    obtain ⟨-, z, hz, z', -, -, hsp, -⟩ := ht
    exact (hx z (hsp.symm.subset (Or.inl rfl)).2).1 (Or.inl hz)
  · rintro ⟨hc, h1, h2⟩
    refine hc.isPubBuilding (fun x ht hu => ?_) fun i hi => (h2 i hi).imp fun x hx => ⟨hx.1, fun ht => hx.2 ((hc.isTrivialCyl_iff hn δ).1 ht)⟩
    by_contra hneg
    have hv : ∀ y ∈ connectedComponent x, y ∉ B.punct → pullOm H.om B.u y = 0 := fun y hy hyP => by
      refine IsVert.pullOm_eq_zero (J := J) ⟨hc.cylHol hyP, fun v => ?_⟩
      by_contra hv
      exact hneg (BuildingData.area_pos hc.finite_punct (fun _ => hc.cylHol) ((hc.isEndMap hn δ).integrable le_rfl) hy hyP hv)
    have h0 : B.area x = 0 := by
      refine (surfaceIntegral_congr hc.finite_punct (τ := fun _ => 0) fun y hy => ?_).trans (by simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral])
      by_cases hyC : y ∈ connectedComponent x
      · rw [indicator_of_mem hyC]; exact hv y hyC hy
      · exact indicator_of_notMem hyC _
    exact (hc.const_or_cyl hn δ hu h0).elim (h1 x hu) fun hv => ht ((hc.isTrivialCyl_iff hn δ).2 hv)

end BuildingData

end SFT
