import SFT.Compactness.HeightBound
import SFT.Compactness.BuildingSurface
import GWMemoir.General.DomainCompactnessTheorem
import GWMemoir.General.CompactnessPresentations

/-!
# The domains of a sequence of buildings of bounded energy

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Section 4 and 10.2.1, 10.2.2.

Let `F_n` be stable connected holomorphic buildings of genus `g` with `μ` marked points and energy at most `Λ`.  Each `F_n` gets the added points of `exists_points_cylinder_decay` and three more points on each component.  All components are then stable, trivial cylinders and constant spheres
included, and the number of all points is bounded by a constant which depends on `J`, `g`, `μ` and `Λ` only.  The marked points, the punctures and the added points are the marked points of one connected noded surface, `OrderedBuilding.toNodal`; it contains all floors, and the matched pairs of punctures between two floors
are nodes.  After passing to a subsequence, all numbers and the orbits with their order are constant, and the surfaces are obtained by gluing from one noded surface, with parameters which tend to `0`.  This uses the compactness theorem for domains once.

* `PointsDecay`: a set of points of a building with the bounds of `exists_points_cylinder_decay`; `PointsDecay.mono`, `PointsDecay.norm_fderiv_le`.
* `exists_isAdded`: the added points of one building.
* `exists_subseq_const`, `GluedSeq.exists_sub_par`: subsequences.
* `DomainSequence`, `DomainSequence.sub`: the subsequence with its surfaces, and further subsequences.
* **`exists_domainSequence`**: it exists.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

/-! ## 1. Subsequences -/

namespace SFT.Compactness

/-- A sequence with finitely many values has a constant subsequence. -/
theorem exists_subseq_const {β : Type*} (f : ℕ → β) (hf : (range f).Finite) : ∃ (b : β) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ i, f (ψ i) = b := by
  have h1 : ∃ b ∈ range f, ∃ᶠ n in atTop, f n = b := by
    by_contra h
    push Not at h
    have h2 : ∀ᶠ n in atTop, ∀ b ∈ range f, f n ≠ b := (eventually_all_finite hf).2 fun b hb => h b hb
    obtain ⟨n, hn⟩ := h2.exists
    exact hn _ ⟨n, rfl⟩ rfl
  obtain ⟨b, -, hb⟩ := h1
  obtain ⟨ψ, h3, h4⟩ := extraction_of_frequently_atTop hb
  exact ⟨b, ψ, h3, h4⟩

/-- **The parameters after passing to a subsequence**: each one is `0` for all indices or for none, and the directions `c/|c|` converge. -/
theorem _root_.GWMemoir.General.GluedSeq.exists_sub_par {m : ℕ} {Y : ℕ → NodalSurface m} (D : GluedSeq Y) :
    ∃ (ψ : ℕ → ℕ) (θ : nodalPts D.X → ℂ), StrictMono ψ ∧ ∀ x : nodalPts D.X, ((∀ i, (D.c (ψ i)).at' x = 0) ∨ ∀ i, (D.c (ψ i)).at' x ≠ 0) ∧ Tendsto (fun i => (D.c (ψ i)).at' x / ‖(D.c (ψ i)).at' x‖) atTop (𝓝 (θ x)) := by
  classical
  have hfin : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  let _ := Fintype.ofFinite (nodalPts D.X)
  obtain ⟨b, ψ, hψ, h1⟩ := exists_subseq_const (fun n (x : nodalPts D.X) => decide ((D.c n).at' x = 0)) (toFinite _)
  have h2 : ∀ n, (fun x : nodalPts D.X => (D.c (ψ n)).at' x / ‖(D.c (ψ n)).at' x‖) ∈ closedBall (0 : nodalPts D.X → ℂ) 1 := fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  obtain ⟨θ, -, ψ', hψ', h3⟩ := (isCompact_closedBall _ _).tendsto_subseq h2
  refine ⟨ψ ∘ ψ', θ, hψ.comp hψ', fun x => ⟨?_, (tendsto_pi_nhds.1 h3) x⟩⟩
  have h4 : ∀ n, decide ((D.c (ψ n)).at' x = 0) = b x := fun n => congrFun (h1 n) x
  cases hb : b x with
  | true => exact Or.inl fun i => of_decide_eq_true ((h4 _).trans hb)
  | false => exact Or.inr fun i => of_decide_eq_false ((h4 _).trans hb)

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Φ : Q → RN N}

/-! ## 2. The added points -/

/-- The constants of `exists_points_cylinder_decay`: the bound `B` for the gradient, the length `L`, the rates `ν`, `μ₀`, `μ`, and the factors `M`, `A`. -/
structure DecayConstants (H : StableHamiltonian E Q n) where
  B : ℝ
  L : ℝ
  ν : ℝ
  μ₀ : ℝ
  μ : orbits H → Bool → ℝ
  M : ℝ → ℝ
  A : ℝ → ℝ

/-- The conditions for the constants: they are positive, and the rates are larger than the weights `δ`. -/
structure DecayConstants.IsGood (c : DecayConstants H) (δ : WeightSelector J) : Prop where
  L_pos : 0 < c.L
  ν_pos : 0 < c.ν
  μ₀_pos : 0 < c.μ₀
  lt_μ : ∀ P b, δ.δ (some P) < c.μ P b
  M_nonneg : ∀ S₀, 0 ≤ c.M S₀
  A_nonneg : ∀ S₀, 0 ≤ c.A S₀

/-- **The bounds off a set `T` of points**, as in `exists_points_cylinder_decay`: the gradient is at most `c.B` at the centre of each holomorphic disc which avoids `T` and the special points, and on each holomorphic cylinder which avoids them the map is near one trivial cylinder or one point, with the constants `c`. -/
structure PointsDecay (Φ : Q → RN N) (c : DecayConstants H) {X : NodedSurface} (C : BuildingData H X) (T : Set X.S) : Prop where
  disc : ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ C.special ∧ φ.symm z ∉ T) → ‖fderiv ℝ (ambC Φ (fun z => C.a (φ.symm z)) fun z => C.u (φ.symm z)) 0‖ ≤ c.B
  cyl : ∀ (z : X.S) (φ : OpenPartialHomeomorph X.S ℂ), X.IsHolChart φ z → ∀ (S₀ : ℝ) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * c.L ≤ R) →
    (∀ p : ℝ × ℝ, p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) → expPolar p ∈ φ.target ∧ X.polar φ p ∉ C.special ∧ X.polar φ p ∉ T) →
    ((∃ P : orbits H, P.1.T ≤ c.B ∧ ∃ (b : Bool) (d m : ℝ), DecaysBoth (S₀ + c.L) (c.M S₀) (c.μ P b) fin R (fun p => ((C.a (X.polar φ p), Φ (C.u (X.polar φ p))) : Tgt N)) (stdEnd (loopR (Φ ∘ (rep P.1).1)) (sgn b * P.1.T) (sgnK b P.1.k) d m)) ∨
      ∃ (d : ℝ) (q : Q), DecaysBoth (S₀ + c.L) (c.M S₀) c.μ₀ fin R (fun p => ((C.a (X.polar φ p), Φ (C.u (X.polar φ p))) : Tgt N)) fun _ => (d, Φ q)) ∧
    ∀ s, S₀ + c.L ≤ s → ∫⁻ p in {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1}, ENNReal.ofReal |cylOm H (fun p => C.u (X.polar φ p)) p| ≤ ENNReal.ofReal (c.A S₀ * Real.exp (-(c.ν * s)))

/-- More points may be added. -/
theorem PointsDecay.mono {c : DecayConstants H} {X : NodedSurface} {C : BuildingData H X} {T T' : Set X.S} (h : PointsDecay Φ c C T) (hT : T ⊆ T') : PointsDecay Φ c C T' where
  disc φ hφ ht hav := h.disc φ hφ ht fun z hz => ⟨(hav z hz).1, fun h1 => (hav z hz).2 (hT h1)⟩
  cyl z φ hφ S₀ fin R hR hav := h.cyl z φ hφ S₀ fin R hR fun p hp => ⟨(hav p hp).1, (hav p hp).2.1, fun h1 => (hav p hp).2.2 (hT h1)⟩

/-- The bound for the gradient on the surface `OrderedBuilding.toNodal`: for unit discs which avoid its special points. -/
theorem PointsDecay.norm_fderiv_le {c : DecayConstants H} {F : OrderedBuilding H J} {T : List F.X.S} {M : ℕ} (hT : F.IsAdded T M) (h : PointsDecay Φ c F.B {x | x ∈ T}) (φ : OpenPartialHomeomorph (F.toNodal hT).S ℂ)
    (hφ : HolChart (F.toNodal hT).j φ) (ht : ball 0 1 ⊆ φ.target) (hav : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ (F.toNodal hT).special) : ‖fderiv ℝ (ambC Φ (fun z => F.B.a (φ.symm z)) fun z => F.B.u (φ.symm z)) 0‖ ≤ c.B :=
  h.disc φ hφ ht fun z hz => ⟨fun h1 => hav z hz ((F.mem_special_toNodal hT).2 (Or.inl h1)), fun h1 => hav z hz ((F.mem_special_toNodal hT).2 (Or.inr h1))⟩

/-- **The added points of one building.**  For given `g`, `μ`, `Λ` there are constants `c` and a number `K` such that each stable connected holomorphic building of genus `g` with `μ` marked points and energy at most `Λ` has a list `T` of distinct points, none of them special, with the bounds `PointsDecay`, such that with the
points of `T` each component is stable.  The number of all ordered points, the height, and the numbers of nodes and components are at most `K`, and so are the periods. -/
theorem exists_isAdded (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (g : ℤ) (μ : ℕ) (Λ : ℝ) :
    ∃ (c : DecayConstants H) (K : ℕ), c.μ₀ = μ₀ ∧ c.IsGood δ ∧ ∀ F : OrderedBuilding H J, F.HasSignature g μ → F.B.EnergyLE Λ →
      F.B.top ≤ K ∧ Nat.card (ConnectedComponents F.X.S) ≤ K ∧ F.X.nodes.ncard ≤ K ∧ (∀ x ∈ F.B.punct, ∀ P : orbits H, F.B.orbit x = some P → P.1.T ≤ K) ∧
      ∃ (T : List F.X.S) (M : ℕ) (h : F.IsAdded T M), M ≤ K ∧ PointsDecay Φ c F.B {x | x ∈ T} ∧ ∀ x : F.X.S, ¬ (F.toNodal h).IsUnstableComponent x := by
  classical
  obtain ⟨K₁, B, L, ν, μ', M, A, hL, hν, hμ, hMA, key⟩ := exists_points_cylinder_decay J hn hN hΦ δ h0 h2 Λ
  obtain ⟨K₂, hK₂⟩ := exists_components_bound_of_energy hn hN J g μ Λ
  refine ⟨⟨B, L, ν, μ₀, μ', M, A⟩, μ + 5 * K₂ + K₁, rfl, ⟨hL, hν, h0, hμ, fun S₀ => (hMA S₀).1, fun S₀ => (hMA S₀).2⟩, fun F hF hΛ => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK₂ F hF hΛ
  refine ⟨by omega, by omega, by omega, fun x hx P hP => (k5 x hx P hP).trans (by exact_mod_cast (by omega : K₂ ≤ μ + 5 * K₂ + K₁)), ?_⟩
  let _ : MeasurableSpace F.X.S := borel _
  have _ : BorelSpace F.X.S := ⟨rfl⟩
  have hloc : LocallyConnectedSpace F.X.S := ChartedSpace.locallyConnectedSpace E2 F.X.S
  let _ := Fintype.ofFinite (ConnectedComponents F.X.S)
  obtain ⟨T₀, hT₀, hTs, hd, hc⟩ := key F.X F.B F.curve hΛ
  -- three more points on each component
  have h3 : ∀ c : ConnectedComponents F.X.S, ∃ A : Finset F.X.S, (A : Set F.X.S) ⊆ connectedComponent (c.out : F.X.S) \ (F.B.special ∪ T₀) ∧ A.card = 3 := fun c => by
    have : NeBot (𝓝[≠] (c.out : F.X.S)) := neBot_nhdsNE_surface _
    have hinf : (connectedComponent (c.out : F.X.S) \ (F.B.special ∪ T₀)).Infinite := (infinite_of_mem_nhds (c.out : F.X.S) (isOpen_connectedComponent.mem_nhds mem_connectedComponent)).sdiff (F.curve.finite_special.union T₀.finite_toSet)
    exact hinf.exists_subset_card_eq 3
  choose A₃ hA₃ hA₃c using h3
  set T : Finset F.X.S := T₀ ∪ Finset.univ.biUnion A₃ with hT
  have hTcard : T.card ≤ K₁ + 3 * K₂ := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add hT₀ (Finset.card_biUnion_le.trans ?_))
    rw [Finset.sum_congr rfl fun c _ => hA₃c c, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    omega
  have hmem : ∀ x ∈ T.toList, x ∉ F.B.special := fun x hx => by
    rcases Finset.mem_union.1 (Finset.mem_toList.1 hx) with h | h
    · exact hTs x h
    · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.1 h
      exact fun h4 => (hA₃ c h).2 (Or.inl h4)
  have hadd : F.IsAdded T.toList (F.points T.toList).length := ⟨connected_quot hF.genus, T.nodup_toList, hmem, rfl⟩
  refine ⟨T.toList, _, hadd, ?_, ?_, fun x hx => ?_⟩
  · -- the number of the points
    have h4 : F.negs.length + F.poss.length ≤ F.B.punct.ncard := by
      have e1 : F.negs.length = F.B.neg.ncard := by
        rw [← List.toFinset_card_of_nodup F.nodup_negs, ← ncard_coe_finset]; congr 1; ext x; simp [F.mem_negs]
      have e2 : F.poss.length = F.B.pos.ncard := by
        rw [← List.toFinset_card_of_nodup F.nodup_poss, ← ncard_coe_finset]; congr 1; ext x; simp [F.mem_poss]
      rw [e1, e2, ← ncard_union_eq F.curve.neg_pos F.curve.finite_neg F.curve.finite_pos]
      exact ncard_le_ncard (union_subset (fun x hx => Or.inr (Or.inl hx)) fun x hx => Or.inl (Or.inl hx)) F.curve.finite_punct
    have h5 := hF.marked
    simp only [OrderedBuilding.points, List.length_append, Finset.length_toList]
    omega
  · have h4 : PointsDecay Φ ⟨B, L, ν, μ₀, μ', M, A⟩ F.B (T₀ : Set F.X.S) := ⟨hd, hc⟩
    exact h4.mono fun x hx => Finset.mem_toList.2 (Finset.mem_union_left _ hx)
  · -- each component is stable
    set c : ConnectedComponents F.X.S := ConnectedComponents.mk x with hcx
    have h8 : connectedComponent (c.out : F.X.S) = connectedComponent x := ConnectedComponents.coe_eq_coe.1 (mk_out _)
    have h9 : (A₃ c : Set F.X.S) ⊆ (F.toNodal hadd).special ∩ connectedComponent x := fun y hy =>
      ⟨(F.mem_special_toNodal hadd).2 (Or.inr (Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hy⟩)))), h8 ▸ (hA₃ c hy).1⟩
    have h10 : 3 ≤ ((F.toNodal hadd).special ∩ connectedComponent x).ncard := by
      rw [← hA₃c c, ← ncard_coe_finset]
      exact ncard_le_ncard h9 ((finite_special _).subset inter_subset_left)
    rcases hx with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (h10.trans h) (by norm_num)
    · have h11 : ((F.toNodal hadd).special ∩ connectedComponent x).ncard = 0 := by
        have := congrArg ncard h
        rwa [ncard_empty] at this
      omega

/-! ## 3. The sequence -/

/-- **A subsequence of a sequence of buildings with its domains**, [BEHWZ], 10.2.2: the surfaces of `F_{κ(i)}` with the marked points, the punctures and the added points `T i` as marked points, in this order (`OrderedBuilding.points`), are the glued surfaces of the sequence `D`.
The height, the numbers of the marked points, the negative and the positive punctures, the added points, the nodes and the components, and the orbit and the floor of each of the `M` points do not depend on `i`; each gluing parameter is `0` for all `i` or for none, and the directions of the parameters converge. -/
structure DomainSequence (F : ℕ → OrderedBuilding H J) where
  κ : ℕ → ℕ
  strictMono : StrictMono κ
  M : ℕ
  T : ∀ i, List (F (κ i)).X.S
  added : ∀ i, (F (κ i)).IsAdded (T i) M
  D : GluedSeq fun i => (F (κ i)).toNodal (added i)
  top : ℕ
  numMarks : ℕ
  numNegs : ℕ
  numPoss : ℕ
  numNodes : ℕ
  numComps : ℕ
  orb : Fin M → OrbitsStar H
  fl : Fin M → ℕ
  θ : nodalPts D.X → ℂ
  top_eq : ∀ i, (F (κ i)).B.top = top
  marks_eq : ∀ i, (F (κ i)).marks.length = numMarks
  negs_eq : ∀ i, (F (κ i)).negs.length = numNegs
  poss_eq : ∀ i, (F (κ i)).poss.length = numPoss
  nodes_eq : ∀ i, (F (κ i)).X.nodes.ncard = numNodes
  comps_eq : ∀ i, Nat.card (ConnectedComponents (F (κ i)).X.S) = numComps
  orbit : ∀ i m, (F (κ i)).B.orbit (((F (κ i)).toNodal (added i)).marked m) = orb m
  floor : ∀ i m, (F (κ i)).B.floor (((F (κ i)).toNodal (added i)).marked m) = fl m
  par : ∀ x, (∀ i, (D.c i).at' x = 0) ∨ ∀ i, (D.c i).at' x ≠ 0
  dir : ∀ x, Tendsto (fun i => (D.c i).at' x / ‖(D.c i).at' x‖) atTop (𝓝 (θ x))
  stable : ∀ i x, ¬ ((F (κ i)).toNodal (added i)).IsUnstableComponent x

namespace DomainSequence

variable {F : ℕ → OrderedBuilding H J}

/-- A further subsequence. -/
def sub (S : DomainSequence F) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : DomainSequence F where
  κ := S.κ ∘ ψ
  strictMono := S.strictMono.comp hψ
  M := S.M
  T i := S.T (ψ i)
  added i := S.added (ψ i)
  D := S.D.comp hψ
  top := S.top
  numMarks := S.numMarks
  numNegs := S.numNegs
  numPoss := S.numPoss
  numNodes := S.numNodes
  numComps := S.numComps
  orb := S.orb
  fl := S.fl
  θ := S.θ
  top_eq i := S.top_eq (ψ i)
  marks_eq i := S.marks_eq (ψ i)
  negs_eq i := S.negs_eq (ψ i)
  poss_eq i := S.poss_eq (ψ i)
  nodes_eq i := S.nodes_eq (ψ i)
  comps_eq i := S.comps_eq (ψ i)
  orbit i := S.orbit (ψ i)
  floor i := S.floor (ψ i)
  par x := (S.par x).imp (fun h i => h (ψ i)) fun h i => h (ψ i)
  dir x := (S.dir x).comp hψ.tendsto_atTop
  stable i := S.stable (ψ i)

/-- The limit surface has the genus of the surfaces of the sequence. -/
theorem arithGenus_eq (S : DomainSequence F) {g : ℤ} (hg : ∀ i, (F i).X.genera = {g}) : S.D.X.arithGenus = g := by
  rw [← OrderedBuilding.arithGenus_toNodal (S.added 0) (hg _), ← arithGenus_iso (S.D.iso 0), SmallDiskStructure.arithGenus_gluedC]

/-- The surfaces as glued surfaces of the limit surface `S.D.X`. -/
def presentation (S : DomainSequence F) : GluedPresentation S.D.X fun i => (F (S.κ i)).toNodal (S.added i) := S.D.presentation

end DomainSequence

/-- **The domains of a sequence of buildings of bounded energy**, [BEHWZ], 10.2.1 and 10.2.2.  Let `F_n` be stable connected holomorphic buildings of genus `g` with `μ` marked points and energy at most `Λ`.  There are constants `c`, which depend on `J`, `g`, `μ` and `Λ` only, such that a subsequence has added points with the bounds
`PointsDecay` for the constants `c`, for which the domains converge, `DomainSequence`. -/
theorem exists_domainSequence (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (g : ℤ) (μ : ℕ) (Λ : ℝ) :
    ∃ c : DecayConstants H, c.μ₀ = μ₀ ∧ c.IsGood δ ∧ ∀ F : ℕ → OrderedBuilding H J, (∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) →
      ∃ S : DomainSequence F, ∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i} := by
  classical
  obtain ⟨c, K, hc0, hc, key⟩ := exists_isAdded J hn hN hΦ δ h0 h2 g μ Λ
  refine ⟨c, hc0, hc, fun F hF => ?_⟩
  choose k1 k2 k3 k4 T M hT hM hTd hst using fun i => key (F i) (hF i).1 (hF i).2
  -- the numbers, the orbits and the floors take finitely many values
  let f : ℕ → (Fin 6 → ℕ) × List (OrbitsStar H × ℕ) := fun i => (![(F i).B.top, (F i).marks.length, (F i).negs.length, (F i).poss.length, (F i).X.nodes.ncard, Nat.card (ConnectedComponents (F i).X.S)], ((F i).points (T i)).map fun x => ((F i).B.orbit x, (F i).B.floor x))
  have hf : (range f).Finite := by
    set P : Set (OrbitsStar H × ℕ) := (insert none (some '' {P : orbits H | P.1.T ≤ K})) ×ˢ Iic K with hP
    have hPf : P.Finite := (((finite_orbits_le hN (K : ℝ)).image _).insert _).prod (finite_Iic K)
    have : Finite P := hPf.to_subtype
    have h3 : (List.map (Subtype.val : P → _) '' {l : List P | l.length ≤ K}).Finite := (List.finite_length_le P K).image _
    refine ((Set.Finite.pi' fun _ : Fin 6 => finite_Iic K).prod h3).subset ?_
    rintro _ ⟨i, rfl⟩
    have hlen : ((F i).points (T i)).length ≤ K := (hT i).length.trans_le (hM i)
    refine ⟨fun j => ?_, ?_⟩
    · have h4 : (F i).marks.length + (F i).negs.length + (F i).poss.length + (T i).length ≤ K := by simpa [OrderedBuilding.points, add_assoc] using hlen
      fin_cases j
      exacts [k1 i, show (F i).marks.length ≤ K by omega, show (F i).negs.length ≤ K by omega, show (F i).poss.length ≤ K by omega, k3 i, k2 i]
    · have h5 : ∀ y ∈ ((F i).points (T i)).map fun x => ((F i).B.orbit x, (F i).B.floor x), y ∈ P := fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        refine ⟨?_, ((F i).curve.floor_le x).trans (k1 i)⟩
        change (F i).B.orbit x ∈ _
        cases h6 : (F i).B.orbit x with
        | none => exact Or.inl rfl
        | some P => exact Or.inr ⟨P, k4 i x (by_contra fun h7 => by rw [((F i).curve.orbit_none x).2 h7] at h6; cases h6) P h6, rfl⟩
      refine ⟨List.pmap Subtype.mk _ h5, ?_, ?_⟩
      · change List.length _ ≤ K
        rw [List.length_pmap, List.length_map]; exact hlen
      · rw [List.map_pmap]; exact (List.pmap_eq_map _).trans (List.map_id _)
  obtain ⟨b, κ₁, hκ₁, hb⟩ := exists_subseq_const f hf
  have hMb : ∀ i, M (κ₁ i) = b.2.length := fun i => by rw [← (hT (κ₁ i)).length, ← hb i, List.length_map]
  have hT' : ∀ i, (F (κ₁ i)).IsAdded (T (κ₁ i)) b.2.length := fun i => hMb i ▸ hT (κ₁ i)
  have hst' : ∀ i x, ¬ ((F (κ₁ i)).toNodal (hT' i)).IsUnstableComponent x := fun i => by
    have h3 : ∀ (M' : ℕ) (e : M (κ₁ i) = M') (h : (F (κ₁ i)).IsAdded (T (κ₁ i)) M') (x : (F (κ₁ i)).X.S), ¬ ((F (κ₁ i)).toNodal h).IsUnstableComponent x := by
      rintro _ rfl h; exact hst (κ₁ i)
    exact h3 _ (hMb i) (hT' i)
  -- one use of the compactness of the domains
  obtain ⟨κ₂, hκ₂, ⟨D⟩⟩ := domainCompactness b.2.length (K + g.natAbs) (fun i => (F (κ₁ i)).toNodal (hT' i)) (fun i => (k2 (κ₁ i)).trans (by omega)) (fun i => (k3 (κ₁ i)).trans (by omega)) fun i => by
    rw [OrderedBuilding.arithGenus_toNodal (hT' i) (hF (κ₁ i)).1.genus]; omega
  obtain ⟨κ₃, θ, hκ₃, hpar⟩ := D.exists_sub_par
  have hb1 : ∀ i j, (f (κ₁ i)).1 j = b.1 j := fun i j => by rw [hb]
  have hb2 : ∀ i (m : Fin b.2.length), ((F (κ₁ i)).B.orbit (((F (κ₁ i)).toNodal (hT' i)).marked m), (F (κ₁ i)).B.floor (((F (κ₁ i)).toNodal (hT' i)).marked m)) = b.2.get m := fun i m => by
    have h3 : (f (κ₁ i)).2 = b.2 := by rw [hb]
    have h4 : (f (κ₁ i)).2.get (m.cast (by rw [h3])) = b.2.get m := by
      simp only [List.get_eq_getElem, h3, Fin.val_cast]
    rw [← h4]
    simp only [f, List.get_eq_getElem, List.getElem_map]
    rfl
  refine ⟨⟨fun i => κ₁ (κ₂ (κ₃ i)), hκ₁.comp (hκ₂.comp hκ₃), b.2.length, fun i => T (κ₁ (κ₂ (κ₃ i))), fun i => hT' (κ₂ (κ₃ i)), D.comp hκ₃, b.1 0, b.1 1, b.1 2, b.1 3, b.1 4, b.1 5, fun m => (b.2.get m).1, fun m => (b.2.get m).2, θ,
    fun i => hb1 _ 0, fun i => hb1 _ 1, fun i => hb1 _ 2, fun i => hb1 _ 3, fun i => hb1 _ 4, fun i => hb1 _ 5, fun i m => congrArg Prod.fst (hb2 _ m), fun i m => congrArg Prod.snd (hb2 _ m), fun x => (hpar x).1, fun x => (hpar x).2, fun i => hst' _⟩, fun i => hTd _⟩

end SFT.Compactness
