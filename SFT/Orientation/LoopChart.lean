import SFT.Orientation.NaturalChart
import SFT.Hamiltonian.Markers

/-!
# Charts whose parametrizations of the orbits begin at given points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2, 11.1 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

A chart contains a parametrization of every periodic orbit which occurs. The construction of the chart leaves it free. For the comparison with asymptotic markers, which refer to a point on every simple orbit, the parametrization begins at this point.

* `exists_loops_at`: such parametrizations, one for each orbit.
* `Building.exists_nat_family_loops`, `Building.exists_nat_chartData_loops`, `Building.exists_nat_chartData_area_loops`: the natural families and the data for a chart with prescribed parametrizations.
* **`exists_triv_loops_at`**: every object is the centre of a chart with a natural family of domains, constant areas of the parts near the centre and parametrizations which begin at the given points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- Parametrizations of the periodic orbits which begin at given points of the orbits. -/
theorem exists_loops_at {bp : orbits H → Q} (hb : IsBase H bp) : ∃ ℓ : ∀ P : orbits H, P.1.reps, ∀ P, (ℓ P).1.1 0 = bp P := by
  have key : ∀ P : orbits H, ∃ γ : P.1.reps, γ.1.1 0 = bp P := fun P => by
    obtain ⟨γ, hγ, t, ht⟩ := hb P
    induction t using QuotientAddGroup.induction_on with
    | H c =>
      have hr : IsEmbeddedLoop E fun s => γ.1 (s + (c : AddCircle (1 : ℝ))) := by
        have e : (fun s : ℝ => γ.1 ((s : AddCircle (1 : ℝ)) + (c : AddCircle (1 : ℝ)))) = (fun t : ℝ => γ.1 (t : AddCircle (1 : ℝ))) ∘ fun s => s + c := rfl
        have hd : ∀ s : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) s (ContinuousLinearMap.id ℝ ℝ) := fun s => ((hasFDerivAt_id s).add_const c).hasMFDerivAt
        refine ⟨?_, fun s s' h => add_right_cancel (γ.2.inj h), fun s => ?_⟩
        · rw [e]; exact γ.2.smooth.comp (contDiff_id.add contDiff_const).contMDiff
        · have h1 := ((γ.2.smooth.mdifferentiable (by simp) (s + c)).hasMFDerivAt.comp s (hd s)).mfderiv
          rw [e, h1]
          exact γ.2.immersion (s + c)
      exact ⟨⟨⟨_, hr⟩, (P.1.mem_reps_iff hγ).2 ⟨(c : AddCircle (1 : ℝ)), fun _ => rfl⟩⟩, (congrArg γ.1 (zero_add _)).trans ht⟩
  choose ℓ hℓ using key
  exact ⟨ℓ, hℓ⟩

/-- Base parametrizations with a prescribed one for every periodic orbit. -/
theorem exists_baseLoops_prescribed [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) :
    ∃ (N : ℕ) (L : BaseLoops B N), (∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') ∧ ∀ z P, B.orbit z = some P → L.γ z = (ℓ P).1.1 := by
  obtain ⟨N, φ, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  refine ⟨N,
    { emb := φ, smooth := h1, embedding := h2.isEmbedding, immersion := h3
      γ := fun z => (B.orbit z).elim (fun _ => B.u z) fun P => (ℓ P).1.1
      mem := fun z P hP => ⟨(ℓ P).1, (ℓ P).2, by rw [hP]; rfl⟩
      iface := fun z z' hz => ?_ }, fun z z' h hs => ?_, fun z P hP => ?_⟩
  · obtain ⟨P, hP⟩ := hB.exists_orbit (z := z) (Or.inl (Or.inr ⟨z', hz⟩))
    rw [← hB.orbit_iface z z' hz, hP]; rfl
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hs
    change (B.orbit z).elim (fun _ => B.u z) _ = (B.orbit z').elim (fun _ => B.u z') _
    rw [← h, hP]; rfl
  · change (B.orbit z).elim (fun _ => B.u z) _ = _
    rw [hP]; rfl

/-- **Natural families for every building over a closed manifold** with prescribed parametrizations `ℓ` of the orbits, with base parametrizations, anchors, constraints and a centre; the discs lie in prescribed neighbourhoods `U z`. -/
theorem Building.exists_nat_family_loops [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ),
      ∀ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) → ∃ (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (P : Finset (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0) (ρ : ℝ), 𝓕.IsNat ρ ∧
      (∀ z z', (α.data.pull e).orbit z = (α.data.pull e).orbit z' → ((α.data.pull e).orbit z).isSome → L.γ z = L.γ z') ∧ (∀ z P, (α.data.pull e).orbit z = some P → L.γ z = (ℓ P).1.1) ∧
      (∀ z ∈ (α.data.pull e).punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      K.pts = P ∧ (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      IsCenter 𝓕.𝔅 L v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
      (∀ z ∈ P, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ ∧ f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ := by
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB := α.isBuilding.pull e le_rfl (δ.δ 0).pos
  refine ⟨I, hI, Y, e, hB, fun U hU => ?_⟩
  obtain ⟨N, L, hL, hℓ⟩ := exists_baseLoops_prescribed ℓ hB
  have hφ : IsProperEmbedding E L.emb := IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  obtain ⟨A, h3, h2⟩ := exists_anchors hB
  obtain ⟨𝔅₀, K₀, v, -, k0, h6, -, h8, -, -⟩ := SFT.exists_stabilizing_constraints hB L hφ r1 r2 r3 r4 r5 A h3
  have h5 := hasStableComponents_sigma (subset_union_right.trans subset_union_left) k0
  have hPs : Disjoint (K₀.pts : Set (NodedSurface.sigma Y).S) (α.data.pull e).special := disjoint_left.2 fun z hz => (h6 z hz).1
  obtain ⟨𝓕, ρ, hsp, hsm⟩ := exists_nat_buildingFamily hB K₀.pts.finite_toSet hPs h5 (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet) hU
  obtain ⟨v₀, hv₀⟩ := exists_center 𝓕.𝔅 L hB
  obtain ⟨K, k1, k2, -, k4, k5, k6⟩ := exists_constraints hB 𝓕.𝔅 L A h3 K₀.pts (fun f z hz => ((h8 f).pts z).1 hz)
    (fun z hz x hx => 𝓕.notMem_disc hx (Or.inr hz) (h6 z hz).1) (fun z hz => (h6 z hz).2.1) K₀.type (fun f z hz => (h8 f).type z hz)
    (fun z hz => (h6 z hz).2.2.1) (U := fun _ => univ) (fun _ _ => univ_mem) hv₀
  refine ⟨N, L, ℛ, O₁, A, K₀.pts, 𝓕, K, v₀, ρ, hsp, hL, hℓ, hsm, k1, ⟨r1, r2, r3, r4, r5⟩, h2, hv₀, h5, fun z hz => ?_, fun f => ⟨k4 f, ?_⟩, k5, k6⟩
  · rw [k2]; exact h6 z hz
  · ext y
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact f.φ.injective.mem_set_image.trans ((h8 f).pts z)

/-- **Charts with natural families, discs in given neighbourhoods and prescribed parametrizations of the orbits**; the neighbourhoods may depend on the building on `⨆ Y`. -/
theorem Building.exists_nat_chartData_loops [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (V' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (_ : B.IsBuilding 3 (δ.δ 0).δ), (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S)
    (hV' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) z, V' hB z ∈ 𝓝 z) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V' X.hB z) ∧ ∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1 := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_nat_family_loops ℓ δ
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, ρ, hsp, hL, hℓ, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, h3, h₀, h4, h5, h7, hv, hv'⟩ := hall (fun z => V z ∩ V' hB z) fun z => inter_mem (hV z) (hV' hB z)
  have hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => (h7 f).2
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  let g : ∀ c, MovingGerm (𝓕.T.F c) := 𝓕.T.movingGerm
  have hfin : ∀ c, Finite (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c =>
    (admissible_markedPieces hB P.finite_toSet (disjoint_left.2 fun z hz => (h5 z hz).1) c).finite
  let _ : ∀ c, Fintype (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c => Fintype.ofFinite _
  obtain ⟨D⟩ := 𝓕.nonempty_goodData K β g h₀ hP (mem_univ _) (fun _ _ _ => mem_univ _) (𝓕.eventually_goodAt K g hβ (𝓕.anchor_notMem_union hB fun i x hx => (h3 i x hx).2) hsp.split
    (fun z hz => (h5 z (h1 ▸ hz)).2.2.1) (fun i υ hυ => (h3 i υ hυ).1) h₀)
  have hD : D.O ∈ 𝓝 (𝓕.pZero N hB v₀) := by
    obtain ⟨V', h6, h7⟩ := D.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hD (hbd 𝓕 (fun z hz => (hsm z hz).trans inter_subset_left) L R hβ h₀))
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  refine ⟨{
      I := I, fintypeI := inferInstance, Y := Y, B := _, hB := hB, N := N, L := L, R := R, A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := h₀, pts_eq := (by rw [h1]), hP := hP, hL := hL, anchor_spec := h3,
      stable := h4, con := fun z hz => ?_, hK := fun f => (h7 f).1, center_dom := hv, center_kap := hv', β := β, hβ := hβ, g := g, U := U, isOpen_U := u2, center_mem_U := u3, invariant_U := u4, near := u5,
      good := fun p hp => D.good p (u1 hp).1, building := fun p hp hr ht => ?_ }, rfl, ⟨α.transportIso le_rfl (δ.δ 0).pos _ e⟩, rfl, ⟨ρ, hsp⟩, fun z hz => (hsm z hz).trans inter_subset_right, hℓ⟩
  · exact h5 z (h1 ▸ hz)
  · obtain ⟨b1, b2⟩ := (u1 hp).2 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-- **Data for a chart with a natural family of domains**, near whose centre the areas of the parts are constant, with prescribed parametrizations of the orbits. -/
theorem Building.exists_nat_chartData_area_loops [CompactSpace Q] (ℓ : ∀ P : orbits H, P.1.reps) (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.AreaNear ∧ ∀ z P, X.B.orbit z = some P → X.L.γ z = (ℓ P).1.1 := by
  have area : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), _ := fun {I} _ {Y B} hB => exists_integral_model (H := H) (I := I) (Y := Y) (B := B) hB
  obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := Building.exists_nat_chartData_loops ℓ δ (fun hB z => (area hB).choose z) (fun hB z => (area hB).choose_spec.1 z) α hβ
  refine ⟨X, h1, h2, h3, h4, ?_, h6⟩
  refine ((area X.hB).choose_spec.2 X.𝓕 h5 X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
  exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1

variable {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-- **A chart centred at a given object** which trivializes the bundle, with a natural family of domains and with constant areas of the parts near the centre, and whose parametrization of each orbit `P` begins at the point `bp P`. -/
theorem exists_triv_loops_at {bp : orbits H → Q} (hb : IsBase H bp) (y : a.S.A.Obj) : ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (∃ ρ, T.i.X.𝓕.IsNat ρ) ∧ T.i.X.AreaNear ∧
    ∀ z P, T.i.X.B.orbit z = some P → T.i.X.L.γ z 0 = bp P := by
  obtain ⟨ℓ, hℓ⟩ := exists_loops_at hb
  obtain ⟨α, hy⟩ := exists_building (a := a) y
  obtain ⟨X₀, -, ⟨e⟩, -, hN, hA, hL⟩ := Building.exists_nat_chartData_area_loops ℓ δ α Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := (h𝒞.and holdsForSmall_crData) X₀
  obtain ⟨U, a1, a2, a3, a4, h2, -, hX⟩ := X₀.exists_isFull hW
  obtain ⟨h3, ⟨D⟩⟩ := h1 U a1 a2 a3 a4 h2
  let i : CRChart δ 𝒞 := ⟨X₀.withU U a1 a2 a3 a4, hX, h3, D⟩
  have hi : (∃ ρ, i.X.𝓕.IsNat ρ) ∧ i.X.AreaNear ∧ ∀ z P, i.X.B.orbit z = some P → i.X.L.γ z 0 = bp P :=
    ⟨hN, hA.withU a1 a2 a3 a4, fun z P h => (congrFun (hL z P h) 0).trans (hℓ P)⟩
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have h4 : zcls a y = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h5, ⟨e'⟩⟩ := hy
    exact h5.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h4
  refine ⟨T, ?_, hT ▸ hi⟩
  have h5 := T.zcls_eq T.mem
  revert h5
  generalize T.ψ y = p
  revert p
  rw [hT]
  intro p h5
  obtain ⟨g, hg⟩ := clsAt_eq (h4.symm.trans h5)
  rw [← hg]; exact smul_centerPt _ g

end SFT
