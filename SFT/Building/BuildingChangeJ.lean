import SFT.Building.AreaGlue
import SFT.Building.ConstraintFunction
import SFT.Building.MapSpaceTransition
import SFT.Building.MapSpaceCenter
import SFT.Building.GluedCenter

/-!
# Buildings on one surface with different complex structures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3; blueprint for the stable buildings, 13.3 (3). `S` is a finite disjoint union of nodal surfaces with the complex
structure `j`, and `k` is a second one with the orientation of `j` and with `k = j` near the special points.

* `AgreesNear` and its consequences: the local conditions at the special points (classes of maps, ends, angles) depend only on the complex structure near these points.
* **`BuildingData.IsBuilding.toJ`**: a building on `(S, k)` is one on `(S, j)`.
* `BuildingData.IsBuilding.glue_zero_iso`: for `a = 0`, `r = 0` the glued data are the building on `(S, k)`.
* **`exists_glueBuilding_iso`**: every building on `(S, k)` with the punctures, floors and orbits of a building `B` on `(S, j)` is `Ψ(0, 0, v)` for a `v ∈ Z_σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. The local conditions -/

section Local

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {x : (NodedSurface.sigma Y).S}

/-- `k = j` near `x`. -/
def AgreesNear (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (x : (NodedSurface.sigma Y).S) : Prop := ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 x, (k y.1).J y.2 = (Y y.1).j.J y.2

/-- A holomorphic coordinate for `k` is one for `j` near a point near which `k = j`. -/
theorem AgreesNear.exists_restr (h : AgreesNear k x) {φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} (hφ : (MultiDisks.withK k).IsHolChart φ x) :
    ∃ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ, (NodedSurface.sigma Y).IsHolChart φ' x ∧ (∀ z, φ'.symm z = φ.symm z) ∧ ∀ y, φ' y = φ y := by
  obtain ⟨U, hU, hUo, hx⟩ := _root_.eventually_nhds_iff.1 h
  refine ⟨φ.restr U, ⟨?_, hφ.2.1, fun y hy => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq]; exact ⟨hφ.1, hx⟩
  · rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq] at hy
    refine ⟨(hφ.2.2 y hy.1).1, fun v => ?_⟩
    have h1 : (NodedSurface.sigma Y).j.J y = (MultiDisks.withK k).j.J y := (hU y hy.2).symm
    rw [h1]
    exact (hφ.2.2 y hy.1).2 v

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [TopologicalSpace R] [ChartedSpace F R] {κ : ℕ} {δ : ℝ}

theorem AgreesNear.isClassNear (h : AgreesNear k x) (hδ : 0 ≤ δ) {u : (NodedSurface.sigma Y).S → R} (hu : (MultiDisks.withK k).IsClassNear (F := F) κ δ u x) :
    (NodedSurface.sigma Y).IsClassNear (F := F) κ δ u x := by
  obtain ⟨φ, s₀, ⟨hφ, hs₀⟩, h1, h2⟩ := hu
  obtain ⟨φ', hφ', e1, -⟩ := h.exists_restr hφ
  obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem univ_mem
  have ep : ∀ p, (NodedSurface.sigma Y).polar φ' p = (MultiDisks.withK k).polar φ p := fun p => e1 _
  set s := max (s₀ + 1) s₁
  have hs : s₀ ≤ s := by linarith [le_max_left (s₀ + 1) s₁]
  refine ⟨φ', s, ⟨hφ', fun p hp => (hs₁ p ((le_max_right _ _).trans hp)).1⟩, fun p hp => ?_, fun ℓ => ?_⟩
  · rw [ep]; exact h1 p (hs.trans hp)
  · refine (congrArg (MemH κ δ) (funext fun p => ?_)).mp (memH_cut hδ (h2 ℓ) s)
    rw [ep]
    exact p1wi_beta_mul (le_max_left _ _) _

theorem AgreesNear.hasEnd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {ε : ℝ} {P : PeriodicOrbit E Q}
    (h : AgreesNear k x) (hδ : 0 ≤ δ) {a : (NodedSurface.sigma Y).S → ℝ} {u : (NodedSurface.sigma Y).S → Q} (hu : (MultiDisks.withK k).HasEnd κ δ ε P a u x) :
    (NodedSurface.sigma Y).HasEnd κ δ ε P a u x := by
  obtain ⟨φ, s₀, hφ, c, γ, hγ, h1, h2⟩ := hu
  obtain ⟨φ', hφ', e1, -⟩ := h.exists_restr hφ.1
  obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem univ_mem
  have ep : ∀ p, (NodedSurface.sigma Y).polar φ' p = (MultiDisks.withK k).polar φ p := fun p => e1 _
  set s := max (s₀ + 1) s₁
  refine ⟨φ', s, ⟨hφ', fun p hp => (hs₁ p ((le_max_right _ _).trans hp)).1⟩, c, γ, hγ, ?_, fun f hf => ?_⟩
  · refine (congrArg (MemH κ δ) (funext fun p => ?_)).mp (memH_cut hδ h1 s)
    rw [ep]; exact p1wi_beta_mul (le_max_left _ _) _
  · refine (congrArg (MemH κ δ) (funext fun p => ?_)).mp (memH_cut hδ (h2 f hf) s)
    rw [ep]; exact p1wi_beta_mul (le_max_left _ _) _

theorem AgreesNear.isDirLimit {T : Type} [TopologicalSpace T] (h : AgreesNear k x) {u : (NodedSurface.sigma Y).S → T} {v : E2} {q : T}
    (hu : (MultiDisks.withK k).IsDirLimit u x v q) : (NodedSurface.sigma Y).IsDirLimit u x v q := by
  obtain ⟨φ, hφ, hv, h1⟩ := hu
  obtain ⟨φ', hφ', e1, e2⟩ := h.exists_restr hφ
  refine ⟨φ', hφ', ?_, h1.congr fun s => congrArg u (e1 _).symm⟩
  have e3 : (φ' : (NodedSurface.sigma Y).S → ℂ) = φ := funext e2
  rw [e3]; exact hv

theorem AgreesNear.isAngle {y : (NodedSurface.sigma Y).S} (h : AgreesNear k x) (h' : AgreesNear k y) {A : Set (E2 × E2)} (hA : (MultiDisks.withK k).IsAngle x y A) :
    (NodedSurface.sigma Y).IsAngle x y A := by
  obtain ⟨v, w, hv, hw, rfl⟩ := hA
  refine ⟨v, w, hv, hw, ?_⟩
  have h1 : (MultiDisks.withK k).j.J x = (NodedSurface.sigma Y).j.J x := h.self_of_nhds
  have h2 : (MultiDisks.withK k).j.J y = (NodedSurface.sigma Y).j.J y := h'.self_of_nhds
  have h3 : (MultiDisks.withK k).rot x = (NodedSurface.sigma Y).rot x := by
    funext θ v; unfold NodedSurface.rot; rw [h1]
  have h4 : (MultiDisks.withK k).rot y = (NodedSurface.sigma Y).rot y := by
    funext θ v; unfold NodedSurface.rot; rw [h2]
  unfold NodedSurface.angleClass
  rw [h3, h4]

end Local

/-! ## 2. Buildings -/

section Global

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}

/-- The data of a building on `(S, k)` as data on `(S, j)`. -/
def BuildingData.toJ (D : BuildingData H (MultiDisks.withK k)) : BuildingData H (NodedSurface.sigma Y) :=
  ⟨D.neg, D.mark, D.pos, D.top, D.floor, D.orbit, D.a, D.u, D.angle⟩

theorem BuildingData.area_toJ (D : BuildingData H (MultiDisks.withK k)) (ho : ∀ c, PreservesOrientation (Y c) (k c)) (x : (NodedSurface.sigma Y).S) :
    D.toJ.area x = D.area x := by
  have : Nonempty (NodedSurface.sigma Y).S := ⟨x⟩
  have : Nonempty (MultiDisks.withK k).S := ⟨x⟩
  have h1 := surfaceIntegral_withK (Y := Y) ho ((connectedComponent x).indicator (pullOm H.om D.u))
  exact ((conn_surfaceIntegral (X := NodedSurface.sigma Y) _).symm.trans h1.symm).trans (conn_surfaceIntegral (X := MultiDisks.withK k) _)

/-- **A building on `(S, k)` is one on `(S, j)`** if `k` has the orientation of `j` and `k = j` near the special points. -/
theorem BuildingData.IsBuilding.toJ {κ : ℕ} {δ : OrbitsStar H → ℝ} {D : BuildingData H (MultiDisks.withK k)} (h : D.IsBuilding κ δ) (hδ : ∀ o, 0 ≤ δ o)
    (ho : ∀ c, PreservesOrientation (Y c) (k c)) (hk : ∀ x ∈ D.special, AgreesNear k x) : D.toJ.IsBuilding κ δ where
  finite_neg := h.finite_neg
  finite_mark := h.finite_mark
  finite_pos := h.finite_pos
  neg_mark := h.neg_mark
  neg_pos := h.neg_pos
  mark_pos := h.mark_pos
  free_nodal := h.free_nodal
  floor_const := h.floor_const
  floor_le := h.floor_le
  floor_node := h.floor_node
  floor_neg := h.floor_neg
  floor_pos := h.floor_pos
  orbit_none := h.orbit_none
  orbit_iface := h.orbit_iface
  continuousOn_a := h.continuousOn_a
  continuousOn_u := h.continuousOn_u
  regular := h.regular
  nodal x y hxy := by
    have h1 := hk x (Or.inr ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩)
    obtain ⟨a1, a2, a3⟩ := h.nodal x y hxy
    exact ⟨h1.isClassNear (hδ _) a1, h1.isClassNear (hδ _) a2, a3⟩
  end_pos z hz P hP := (hk z (punct_subset_special (Or.inl hz))).hasEnd (hδ _) (h.end_pos z hz P hP)
  end_neg z hz P hP := (hk z (punct_subset_special (Or.inr hz))).hasEnd (hδ _) (h.end_neg z hz P hP)
  angle_iface z z' hz := (hk z (Or.inr (IsIface.mem_nodalPts (B := D) hz).1)).isAngle (hk z' (Or.inr (IsIface.mem_nodalPts (B := D) hz).2)) (h.angle_iface z z' hz)
  angle_empty := h.angle_empty
  angle_match z z' v hv := by
    have hz : D.IsIface z z' := by
      by_contra h1
      have h2 : v ∈ D.angle z z' := hv
      rw [h.angle_empty z z' h1] at h2; exact h2
    obtain ⟨q, h1, h2⟩ := h.angle_match z z' v hv
    exact ⟨q, (hk z (Or.inr hz.mem_nodalPts.1)).isDirLimit h1, (hk z' (Or.inr hz.mem_nodalPts.2)).isDirLimit h2⟩
  area_nonneg x := (D.area_toJ ho x).symm ▸ h.area_nonneg x
  stable x h1 h2 := (D.area_toJ ho x).symm ▸ h.stable x h1 h2
  nontrivial := h.nontrivial

/-! ## 3. The unglued buildings of a type as points of the parameter space -/

/-- `D` and `B` have the same punctures, marked points, floors and orbits. -/
structure BuildingData.SameType (D B : BuildingData H (NodedSurface.sigma Y)) : Prop where
  neg : D.neg = B.neg
  mark : D.mark = B.mark
  pos : D.pos = B.pos
  top : D.top = B.top
  floor : D.floor = B.floor
  orbit : D.orbit = B.orbit

private theorem floorIndex_zero'' {m i : ℕ} (hi : i ≤ m) : floorIndex (0 : Fin m → ℝ) i = i := by
  induction i with
  | zero => exact floorIndex_zero _
  | succ i ih => exact (floorIndex_succ_of_eq (r := (0 : Fin m → ℝ)) (m := ⟨i, hi⟩) rfl).trans (by rw [ih (by omega)])

/-- **For `a = 0`, `r = 0` the glued data are the building `D` on `(S, k)`**, if the maps and the angles are those of `D`. -/
theorem BuildingData.IsBuilding.glue_zero_iso [T2Space Q] {κ : ℕ} {δ : OrbitsStar H → ℝ} {D : BuildingData H (MultiDisks.withK k)} (hD : D.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o)
    {B : BuildingData H (NodedSurface.sigma Y)} (hBs : B.IsShape) (hs : D.toJ.SameType B) (hang : ∀ z z', B.angle z z' = D.angle z z') (𝒟 : MultiDisks Y) {a : MultiPar Y} {r : Fin B.top → ℝ}
    (h0 : a = 0) (hr : r = 0) (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {a' : (𝒟.glued a hk).S → ℝ} {u' : (𝒟.glued a hk).S → Q}
    (ha' : ∀ p ∉ B.punct, a' (𝒟.proj a hk p) = D.a p) (hu' : ∀ p ∉ B.punct, u' (𝒟.proj a hk p) = D.u p) :
    ∃ h : (B.glue 𝒟 a r hk a' u').IsBuilding κ δ, Nonempty (Building.Iso (⟨_, _, hD⟩ : Building H κ δ) ⟨_, _, h⟩) := by
  subst h0 hr
  have hpu : D.punct = B.punct := by
    have h1 : D.toJ.punct = B.punct := by
      simp only [BuildingData.punct, BuildingData.posAll, BuildingData.negAll, BuildingData.IsIface, hs.neg, hs.pos, hs.floor]
    exact h1
  have hc : 𝒟.core 0 = univ := eq_univ_of_forall fun p x hx => absurd rfl hx
  have hd : 𝒟.dom 0 = univ := eq_univ_of_forall fun p => MultiDisks.core_subset_dom (hc ▸ mem_univ p)
  have ha : B.Admissible (0 : MultiPar Y) (0 : Fin B.top → ℝ) := ⟨fun _ => le_rfl, fun z z' h m _ => by
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
    rw [MultiPar.at_mk]
    exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  let e : (𝒟.glued 0 hk).Iso (MultiDisks.withK k) := (𝒟.gluedZeroIso hk).symm
  have he : ∀ p, e.φ (𝒟.proj 0 hk p) = p := fun p => (𝒟.gluedZeroIso hk).symm_φ_apply p
  have he' : ∀ ζ, 𝒟.proj 0 hk (e.φ ζ) = ζ := fun ζ => (𝒟.gluedZeroIso hk).φ_symm_apply ζ
  have himg : ∀ A : Set (NodedSurface.sigma Y).S, 𝒟.proj 0 hk '' A = e.φ ⁻¹' A := fun A => by
    ext ζ
    exact ⟨fun ⟨p, hp, h⟩ => (show e.φ ζ ∈ A by rw [← h, he p]; exact hp), fun h => ⟨_, h, he' ζ⟩⟩
  have hrel : Rel (D.pull e) (B.glue 𝒟 0 0 hk a' u') := by
    refine ⟨?_, ?_, ?_, funext fun ζ => ?_, funext fun ζ => funext fun ζ' => ?_, fun ζ hζ => ?_, 0, fun ζ hζ => ?_⟩
    · exact (himg _).trans (congrArg (fun A : Set (NodedSurface.sigma Y).S => e.φ ⁻¹' A) hs.neg.symm)
    · exact (himg _).trans (congrArg (fun A : Set (NodedSurface.sigma Y).S => e.φ ⁻¹' A) hs.mark.symm)
    · exact (himg _).trans (congrArg (fun A : Set (NodedSurface.sigma Y).S => e.φ ⁻¹' A) hs.pos.symm)
    · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
      refine (hBs.glue_floor hk ha hp).trans ((floorIndex_zero'' (hBs.floor_le p)).trans ?_)
      exact (congrFun hs.floor.symm p).trans (congrArg D.floor (he p).symm)
    · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
      obtain ⟨p', hp', rfl⟩ := MultiDisks.exists_rep hk ζ'
      have h1 : (D.pull e).angle (𝒟.proj 0 hk p) (𝒟.proj 0 hk p') = Prod.map (𝒟.D 0 hk p) (𝒟.D 0 hk p') '' D.angle p p' := by
        refine (e.angle_preimage _ _ _).trans ?_
        rw [he p, he p']
        rfl
      rw [h1, ← hang p p']
      ext w
      constructor
      · rintro ⟨z, z', -, -, h2, h3, h4⟩
        have h5 : z = p := (he z).symm.trans ((congrArg e.φ h2).trans (he p))
        have h6 : z' = p' := (he z').symm.trans ((congrArg e.φ h3).trans (he p'))
        rw [h5, h6] at h4
        exact h4
      · rintro ⟨w, hw, rfl⟩
        have h2 : B.IsIface p p' := by
          by_contra h2
          rw [hBs.angle_empty p p' h2] at hw
          exact hw
        have h3 : (0 : MultiPar Y).at' p = 0 := by
          obtain ⟨c, x, rfl, -⟩ := mem_nodes_sigma.1 h2.1
          rw [MultiPar.at_mk]
          rfl
        exact ⟨p, p', h2, h3, rfl, rfl, w, hw, rfl⟩
    · rw [BuildingData.punct_pull] at hζ
      have h1 := hu' (e.φ ζ) (hpu ▸ hζ)
      rw [he'] at h1
      exact h1
    · rw [BuildingData.punct_pull] at hζ
      have h1 := ha' (e.φ ζ) (hpu ▸ hζ)
      rw [he'] at h1
      exact h1.trans (add_zero _).symm
  have h := (hD.pull e hκ hδ).congr (fun o => (hδ o).le) hrel (funext fun ζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact (hBs.glue_orbit hk (hc ▸ subset_univ _) hp).trans ((congrFun hs.orbit.symm p).trans (congrArg D.orbit (he p).symm))) ((floorIndex_zero'' le_rfl).trans hs.top.symm)
  exact ⟨h, ⟨(Building.Iso.ofRel (α := ⟨_, _, h⟩) (β := ⟨_, _, hD⟩) e hrel.symm).symm⟩⟩

variable {J : H.CompatibleJ} {δ : WeightSequence J} {N : ℕ} {B : BuildingData H (NodedSurface.sigma Y)}

/-- **Every building `D` on `(S, k)` with the punctures, floors and orbits of `B` is of the form `Ψ(0, 0, v)`**, `v ∈ Z_σ`, for the structure `k`. -/
theorem exists_glueBuilding_iso [T2Space Q] (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    {D : BuildingData H (MultiDisks.withK k)} (hD : D.IsBuilding 3 (δ.δ 0).δ) (hD' : D.toJ.IsBuilding 3 (δ.δ 0).δ) (hs : D.toJ.SameType B) :
    ∃ v : (ZSp δ hB N) 0, ∀ {β : ℝ → ℝ}, IsCutoff β → (∀ ζ ∉ (glueBuilding β 𝔅 L hk (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0)).punct,
        (glueMap β 𝔅 L hk (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0) ζ).2 ∈ range L.emb) ∧
      ∃ h : (glueBuilding β 𝔅 L hk (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0)).IsBuilding 3 (δ.δ 0).δ,
        Nonempty (Building.Iso (⟨_, _, hD⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, h⟩) := by
  obtain ⟨𝔅', -⟩ := exists_buildingDisks hD' (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨L', hL'⟩ := exists_baseLoops hD' L.smooth L.embedding L.immersion
  obtain ⟨v₀, hv₀, hang₀⟩ := exists_center 𝔅' L' hD'
  have hc : CombIso (NodedSurface.Iso.refl (NodedSurface.sigma Y)) B D.toJ :=
    ⟨fun x => by rw [hs.neg]; exact Iff.rfl, fun x => by rw [hs.pos]; exact Iff.rfl, fun x => (congrFun hs.floor x).symm, fun x => (congrFun hs.orbit x).symm⟩
  obtain ⟨Θ, -, h1, h2⟩ := exists_transition hc hB hD' 𝔅 𝔅' L L' hL'.symm
  set v := Θ v₀ with hv
  set x : (GSp δ hB N) 0 := ((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) with hx
  have hpu : D.toJ.punct = B.punct := by simp only [BuildingData.punct, BuildingData.posAll, BuildingData.negAll, BuildingData.IsIface, hs.neg, hs.pos, hs.floor]
  have hmap : ∀ p ∉ B.punct, mapOf δ 𝔅 L hB v p = (D.a p, L.emb (D.u p)) := fun p hp => by
    refine (h1 v₀ p hp).trans ((hv₀ p (hpu ▸ hp)).trans ?_)
    rw [hL']; rfl
  have hang : ∀ z z', angleOf δ 𝔅 hB v z z' = D.angle z z' := fun z z' => by
    rw [hv, h2 v₀ z z']
    have h3 := hang₀ z z'
    have h4 : ∀ (z : (NodedSurface.sigma Y).S) (w : E2), (NodedSurface.Iso.refl (NodedSurface.sigma Y)).D z w = w := fun z w => by
      change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) id z w = w
      rw [mfderiv_id]; rfl
    ext w
    simp only [mem_ofPred_eq, h4]
    exact Set.ext_iff.1 h3 w
  have hx' : x ∈ glueDom hB := mem_glueDom_zero (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v
  have hw : ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ p ∉ B.punct, glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) = (D.a p, L.emb (D.u p)) := fun hβ p hp => (glueMap_zero hk hβ v hp).trans (hmap p hp)
  have hd : MultiDisks.dom 𝔅.𝒟 (gluePar x) = univ := by
    rw [hx, gluePar_center v]
    exact eq_univ_of_forall fun p => MultiDisks.core_subset_dom fun x hx => absurd rfl hx
  refine ⟨v, fun hβ => ⟨fun ζ hζ => ?_, ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    rw [hw hβ p fun h => hζ ((glueBuilding_punct hk hx').symm.subset ⟨p, ⟨h, hd ▸ mem_univ p⟩, rfl⟩)]
    exact mem_range_self _
  · refine hD.glue_zero_iso le_rfl (δ.δ 0).pos (isShape_withAngles 𝔅 v) ⟨hs.neg, hs.mark, hs.pos, hs.top, hs.floor, hs.orbit⟩ hang 𝔅.𝒟 (gluePar_center v) rfl hk (fun p hp => ?_) fun p hp => ?_
    · exact congrArg Prod.fst (hw hβ p hp)
    · exact glueQ_eq hk (congrArg Prod.snd (hw hβ p hp))

end Global

end SFT
