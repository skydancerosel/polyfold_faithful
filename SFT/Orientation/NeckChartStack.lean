import SFT.Orientation.NeckLetters
import SFT.Orientation.NeckFitDeck
import SFT.Orientation.NeckChartStab
import SFT.Orientation.ChartFloors
import SFT.Invariance.FrameBasePoints

/-!
# The orientation of the glued maps of a chart with two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §8.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The chart is centred at a building without nodal pairs inside the floors, and its parametrization of each periodic orbit begins at the base point of the trivialization in `𝔉`. Then the coordinates at the interface pairs may be taken from `𝔉`, with any choice of the marker on the orbit, the same one at both points of a pair.

* `eq_of_reps`: two parametrizations of a simple orbit with the same value at `0` are equal. `exists_marking_frames`: the coordinates at the interface pairs given by `𝔉`.
* `Partition.free`: a partition of a surface, when all nodal points are punctures.
* **`exists_orbitData_pairs`**: orbit data over `𝔉` which are prescribed at the free punctures and have the fitted coordinates at the pairs. **`exists_endFrames_pairs`**: frames for them which are the frames of the necks at the pairs.
* **`GluedMaps.read_floors`**: for one glued map of the family, the orientation `mapOr` read by a stabilization. **`GluedMaps.eventually_read_floors`**: for all small parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

/-! ## 1. Parametrizations with the same base point -/

section Loops

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- **Two parametrizations of a simple orbit with the same value at `0` are equal.** -/
theorem eq_of_reps {P : PeriodicOrbit E Q} {γ γ' : EmbeddedLoop E Q} (h : γ ∈ P.reps) (h' : γ' ∈ P.reps) (h0 : γ'.1 0 = γ.1 0) : γ' = γ := by
  obtain ⟨c, hc⟩ := (P.mem_reps_iff h).1 h'
  have h1 : (0 : S¹) + c = 0 := γ.2.inj ((hc 0).symm.trans h0)
  rw [zero_add] at h1
  subst h1
  exact Subtype.ext (funext fun t => by rw [hc, add_zero])

end Loops

/-- **A partition of the surface**, for the system in which all points with weights are punctures. -/
def _root_.SFT.EndSystem.Partition.free {X : NodedSurface} {W : EndSystem X} {I : Type} (𝒰 : W.Partition I) : W.free.Partition I where
  U := 𝒰.U
  closed := 𝒰.closed
  sat _ _ _ h := absurd h (notMem_empty _)
  cover := 𝒰.cover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}

/-- The parametrizations of the orbits in the chart begin at the base points of `𝔉`. -/
def IsBasedAt (X : ChartData δ) {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) : Prop := ∀ z P, X.B.orbit z = some P → X.L.γ z 0 = 𝔉.basePoint P

theorem IsBasedAt.loop_eq {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hb : IsBasedAt X 𝔉) {z : (NodedSurface.sigma X.Y).S} {P : orbits H} (hP : X.B.orbit z = some P) : (𝔉.ψ P).loop = X.L.γ z := by
  obtain ⟨γ, hγ, hγ'⟩ := 𝔉.isFor P
  obtain ⟨γ', h1, h2⟩ := X.L.mem z P hP
  have h3 : γ' = γ := eq_of_reps hγ h1 (by
    have := hb z P hP
    rw [h2] at this
    rw [this, ← hγ']; rfl)
  rw [hγ', h2, h3]

/-- The coordinates at the interface pairs are those of `𝔉`. -/
def Marking.IsOf (μ : Marking X) {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) : Prop := ∀ (z : IfacePair X.B) P, X.B.orbit z.1.1 = some P → μ.ψ z = 𝔉.ψ P

/-- **The coordinates at the interface pairs given by `𝔉`**, for each choice of the markers. -/
theorem exists_marking_frames {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hb : IsBasedAt X 𝔉) (j : IfacePair X.B → ℤ) : ∃ μ : Marking X, μ.j = j ∧ μ.IsOf 𝔉 := by
  choose P hP using fun z : IfacePair X.B => X.hB.exists_orbit (iface_punct z).1
  refine ⟨⟨fun z => 𝔉.ψ (P z), fun z => hb.loop_eq (hP z), j⟩, rfl, fun z P' hP' => ?_⟩
  have : P z = P' := Option.some.inj ((hP z).symm.trans hP')
  exact congrArg 𝔉.ψ this

/-! ## 2. Orbit data and frames at all punctures -/

section Data

variable [IsEmpty (FloorNode X.B)]

theorem free_Γ_eq (x : (endSystem δ X.hB).free.Γ) : x.1 ∈ (endSystem δ X.hB).Γ := by
  rcases x.2 with h | ⟨p, hp, -⟩
  · exact h
  · exact isEmptyElim (⟨p, hp⟩ : FloorNode X.B)

/-- The puncture of the pair, among all points with weights. -/
def pairΓ (j : Pr X.B) (b : Bool) : (endSystem δ X.hB).free.Γ := ⟨pairPt (j, b), pairPt_mem_free (j, b)⟩

theorem pairΓ_inj {j j' : Pr X.B} {b b' : Bool} (h : pairΓ j b = pairΓ j' b') : j = j' ∧ b = b' := by
  have := pairPt_injective X.hB (congrArg Subtype.val h : pairPt (j, b) = pairPt (j', b'))
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The data at one puncture are the fitted ones: `ε = 1` and the rotation `-(m + j)/k` at the first point of a pair, `ε = -1` and the rotation `(m + j)/k + ϑ` at the second. -/
def IsPairData (μ : Marking X) (𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u) : Prop := ∀ (z : IfacePair X.B) (P : orbits H), X.B.orbit z.1.1 = some P →
  (𝒪.φ (pairΓ (.inl z) false) = rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ 𝒪.ε (pairΓ (.inl z) false) = 1 ∧ 𝒪.P (pairΓ (.inl z) false) = P.1 ∧ 𝒪.ψ (pairΓ (.inl z) false) = μ.ψ z) ∧
  (𝒪.φ (pairΓ (.inl z) true) = rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ 𝒪.ε (pairΓ (.inl z) true) = -1 ∧ 𝒪.P (pairΓ (.inl z) true) = P.1 ∧ 𝒪.ψ (pairΓ (.inl z) true) = μ.ψ z)

set_option maxHeartbeats 800000 in
/-- **Orbit data over `𝔉` at all punctures of the building.** At the free punctures they are those of `𝒪₀`, so the markers are prescribed there; at the pairs they are the fitted ones. -/
theorem exists_orbitData_pairs {m k : ℕ} {𝔉 : OrbitFrames (δ.δ m) k} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {μ : Marking X} (hμ : μ.IsOf 𝔉) {𝒪₀ : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} (hU : 𝒪₀.Uses 𝔉 m) :
    ∃ 𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u, 𝒪.Uses 𝔉 m ∧ IsPairData μ 𝒪 ∧ ∀ x : (endSystem δ X.hB).free.Γ, (∀ j b, x ≠ pairΓ j b) →
      𝒪.φ x = 𝒪₀.φ ⟨x.1, free_Γ_eq x⟩ ∧ 𝒪.ε x = 𝒪₀.ε ⟨x.1, free_Γ_eq x⟩ ∧ 𝒪.at_ x = 𝒪₀.at_ ⟨x.1, free_Γ_eq x⟩ := by
  classical
  -- the data at one point: `D x φ ε P ψ`
  let D : (endSystem δ X.hB).free.Γ → OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ → ℝ → orbits H → SpecialCoord J (stdCS (n - 1)) → Prop := fun x φ ε P ψ =>
    (∃ c γ, OrbitEndAt (endSystem δ X.hB).free J X.B.a X.B.u x.1 φ ε c P.1 γ ∧ ψ.loop = γ.1) ∧ ψ = 𝔉.ψ P ∧ (δ.δ m).δ (some P) = (endSystem δ X.hB).free.w m x.1
  have hpair : ∀ z : IfacePair X.B, ∃ (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) (P : orbits H), X.B.orbit z.1.1 = some P ∧
      (𝒪.φ ⟨z.1.1, (iface_punct z).1⟩ = rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ 𝒪.ε ⟨z.1.1, (iface_punct z).1⟩ = 1 ∧ 𝒪.P ⟨z.1.1, (iface_punct z).1⟩ = P.1 ∧ 𝒪.ψ ⟨z.1.1, (iface_punct z).1⟩ = μ.ψ z) ∧
      (𝒪.φ ⟨z.1.2, (iface_punct z).2⟩ = rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ 𝒪.ε ⟨z.1.2, (iface_punct z).2⟩ = -1 ∧ 𝒪.P ⟨z.1.2, (iface_punct z).2⟩ = P.1 ∧ 𝒪.ψ ⟨z.1.2, (iface_punct z).2⟩ = μ.ψ z) := fun z => by
    obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨γ, -, hγ'⟩ := X.L.mem _ P hP
    obtain ⟨𝒪, h1, h2⟩ := exists_orbitData_fit_deck (μ.j z) hB z hP hγ' ((μ.loop z).trans hγ')
    exact ⟨𝒪, P, hP, h1, h2⟩
  choose 𝒪p P hP hL hR using hpair
  have hw : ∀ z : IfacePair X.B, ∀ b, (δ.δ m).δ (some (P z)) = (endSystem δ X.hB).free.w m (pairΓ (.inl z) b).1 := fun z b => by
    cases b
    · exact congrArg (δ.δ m).δ (hP z).symm
    · exact congrArg (δ.δ m).δ ((hP z).symm.trans (X.hB.orbit_iface _ _ z.2))
  have ends : ∀ (z : IfacePair X.B) (x : (endSystem δ X.hB).Γ) {φ ε} (hφ : (𝒪p z).φ x = φ) (hε : (𝒪p z).ε x = ε) (h1 : (𝒪p z).P x = (P z).1) (h2 : (𝒪p z).ψ x = μ.ψ z),
      ∃ c γ, OrbitEndAt (endSystem δ X.hB).free J X.B.a X.B.u x.1 φ ε c (P z).1 γ ∧ (μ.ψ z).loop = γ.1 := fun z x φ ε hφ hε h1 h2 =>
    ⟨(𝒪p z).c x, (𝒪p z).γ x, by have := ((𝒪p z).end_ x).free; rwa [hφ, hε, h1] at this, by rw [← h2]; exact (𝒪p z).hψ x⟩
  have key : ∀ x : (endSystem δ X.hB).free.Γ, ∃ φ ε P' ψ, D x φ ε P' ψ ∧
      (∀ z, x = pairΓ (.inl z) false → φ = rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / (P z).1.k)) (X.𝓕.𝔅.chart z.1.1) ∧ ε = 1 ∧ P' = P z ∧ ψ = μ.ψ z) ∧
      (∀ z, x = pairΓ (.inl z) true → φ = rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + μ.j z) / (P z).1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2) ∧ ε = -1 ∧ P' = P z ∧ ψ = μ.ψ z) ∧
      ((∀ j b, x ≠ pairΓ j b) → φ = 𝒪₀.φ ⟨x.1, free_Γ_eq x⟩ ∧ ε = 𝒪₀.ε ⟨x.1, free_Γ_eq x⟩ ∧ P' = 𝒪₀.at_ ⟨x.1, free_Γ_eq x⟩) := fun x => by
    by_cases h1 : ∃ z : IfacePair X.B, x = pairΓ (.inl z) false
    · obtain ⟨z, rfl⟩ := h1
      refine ⟨_, 1, P z, μ.ψ z, ⟨ends z ⟨z.1.1, (iface_punct z).1⟩ (hL z).1 (hL z).2.1 (hL z).2.2.1 (hL z).2.2.2, hμ z _ (hP z), hw z false⟩, fun z' e => ?_, fun z' e => absurd (pairΓ_inj e).2 (by simp), fun h => absurd rfl (h _ _)⟩
      obtain rfl := Sum.inl.inj (pairΓ_inj e).1
      exact ⟨rfl, rfl, rfl, rfl⟩
    by_cases h2 : ∃ z : IfacePair X.B, x = pairΓ (.inl z) true
    · obtain ⟨z, rfl⟩ := h2
      refine ⟨_, -1, P z, μ.ψ z, ⟨ends z ⟨z.1.2, (iface_punct z).2⟩ (hR z).1 (hR z).2.1 (hR z).2.2.1 (hR z).2.2.2, hμ z _ (hP z), hw z true⟩, fun z' e => absurd (pairΓ_inj e).2 (by simp), fun z' e => ?_, fun h => absurd rfl (h _ _)⟩
      obtain rfl := Sum.inl.inj (pairΓ_inj e).1
      exact ⟨rfl, rfl, rfl, rfl⟩
    · let y : (endSystem δ X.hB).Γ := ⟨x.1, free_Γ_eq x⟩
      exact ⟨𝒪₀.φ y, 𝒪₀.ε y, 𝒪₀.at_ y, 𝒪₀.ψ y, ⟨⟨𝒪₀.c y, 𝒪₀.γ y, (𝒪₀.end_ y).free, 𝒪₀.hψ y⟩, hU.ψ_eq y, hU.w_eq y⟩, fun z e => absurd ⟨z, e⟩ h1, fun z e => absurd ⟨z, e⟩ h2, fun _ => ⟨rfl, rfl, rfl⟩⟩
  choose φ ε P' ψ h3 h4 h5 h6 using key
  choose h7 h8 h9 using h3
  choose c γ h10 h11 using h7
  refine ⟨⟨φ, ε, c, fun x => (P' x).1, γ, h10, ψ, h11⟩, ⟨h8, h9⟩, fun z P₁ hP₁ => ?_, fun x hx => h6 x hx⟩
  obtain rfl : P z = P₁ := Option.some.inj ((hP z).symm.trans hP₁)
  obtain ⟨a1, a2, a3, a4⟩ := h4 _ z rfl
  obtain ⟨b1, b2, b3, b4⟩ := h5 _ z rfl
  exact ⟨⟨a1, a2, congrArg Subtype.val a3, a4⟩, b1, b2, congrArg Subtype.val b3, b4⟩

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {M : ℕ} (e : Fin M ≃ Pr X.B) {T : ∀ j, PairFrameAt 𝒜 h j}

/-- The puncture of the pair `e i`, the positive one of the lower floor at `true`. -/
def nbΓ (b : Bool) (i : Fin M) : (endSystem δ X.hB).free.Γ := pairΓ (e i) (!b)

variable (T) in
theorem nbF_x (b : Bool) (i : Fin M) : (nbF e T b i).x = (nbΓ e b i).1 := by
  cases b
  exacts [(T (e i)).at₂, (T (e i)).at₁]

theorem nbΓ_inj {b b' : Bool} {i i' : Fin M} (h : nbΓ e b i = nbΓ e b' i') : b = b' ∧ i = i' :=
  ⟨Bool.not_inj (pairΓ_inj h).2, e.injective (pairΓ_inj h).1⟩

/-- **The data at the pairs**: the signs, and the same orbit at both points. -/
theorem IsPairData.nb {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hp : IsPairData μ 𝒪) (i : Fin M) : 𝒪.ε (nbΓ e true i) = 1 ∧ 𝒪.ε (nbΓ e false i) = -1 ∧ 𝒪.at_ (nbΓ e false i) = 𝒪.at_ (nbΓ e true i) := by
  unfold nbΓ
  rcases e i with z | z
  · obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨⟨-, h1, h2, -⟩, -, h3, h4, -⟩ := hp z P hP
    exact ⟨h1, h3, Subtype.ext (h4.trans h2.symm)⟩
  · exact isEmptyElim z

theorem IsPairData.S_eq {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hp : IsPairData μ 𝒪) (hj : IsMarked μ T) (z : IfacePair X.B) : (T (.inl z)).S = sumSmLoop (𝒪.orb (pairΓ (.inl z) false)) ∧ (T (.inl z)).S = sumSmLoop (𝒪.orb (pairΓ (.inl z) true)) := by
  obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
  obtain ⟨⟨-, -, a3, a4⟩, -, -, b3, b4⟩ := hp z P hP
  have h1 := (hj z P hP).2.2.1
  exact ⟨h1.trans (congrArg sumSmLoop (orbS_congr _ _ _ _ a3 a4).symm), h1.trans (congrArg sumSmLoop (orbS_congr _ _ _ _ b3 b4).symm)⟩

/-- The loops of the frames at the pairs are those of `𝔉`. -/
theorem IsPairData.loops_eq {m k : ℕ} {𝔉 : OrbitFrames (δ.δ m) k} {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hp : IsPairData μ 𝒪) (hj : IsMarked μ T) (hU : 𝒪.Uses 𝔉 m) : (fun i => (T (e i)).S) = fun i => sumSmLoop (𝔉.loop (𝒪.at_ (nbΓ e true i))) := funext fun i => by
  have key : ∀ j : Pr X.B, (T j).S = sumSmLoop (𝔉.loop (𝒪.at_ (pairΓ j false))) := fun j => by
    rcases j with z | z
    · exact (hp.S_eq hj z).1.trans (congrArg sumSmLoop (orbS_congr _ _ _ _ rfl (hU.ψ_eq _)))
    · exact isEmptyElim z
  exact key (e i)

/-- `0` is not an eigenvalue of the asymptotic operators of the orbits. -/
theorem zero_notMem_loop {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) (P : orbits H) : (0 : ℝ) ∉ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop P).1) := fun h0 => by
  have h1 := spec_orbS P.2 (𝔉.isFor P) (d.admissible P) 0 h0
  rw [abs_zero] at h1
  exact (d.pos (some P)).not_gt h1

set_option maxHeartbeats 800000 in
-- the frames of the necks are compared with the orbit data at both points of each pair
/-- **Frames for the orbit data** which are the frames of the necks at the pairs. -/
theorem exists_endFrames_pairs {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hp : IsPairData μ 𝒪) (hT : ∀ j, IsFitted 𝒜 h (T j)) (hj : IsMarked μ T) : ∃ L : EndFrames 𝒜 h.free 𝒪, ∀ b i, L.Θ (nbΓ e b i) = nbF e T b i := by
  -- the properties of one frame
  let G : (endSystem δ X.hB).free.Γ → (mapBundle 𝒜 h.free).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u) → Prop := fun x Θ =>
    Θ.x = x.1 ∧ Θ.x ∈ Θ.U ∧ Θ.J₀ = sumCS (stdCS (n - 1)) ∧ Θ.loop = 𝒪.loop x ∧ Θ.φ = 𝒪.φ x ∧
      ∀ k m, P1WiEnd k ((endSystem δ X.hB).free.w m Θ.x) fun p => Θ.Λ ((NodedSurface.sigma X.Y).polar Θ.φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)
  have key : ∀ j : Pr X.B, G (pairΓ j false) (T j).Φ₁ ∧ G (pairΓ j true) (T j).Φ₂ := fun j => by
    rcases j with z | z
    swap
    · exact isEmptyElim z
    obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hp z P hP
    obtain ⟨c1, c2, -, c4, -⟩ := hj z P hP
    obtain ⟨s1, s2⟩ := hp.S_eq hj z
    have l1 : 𝒪.loop (pairΓ (.inl z) false) = (T (.inl z)).S := (if_pos a2).trans s1.symm
    have l2 : 𝒪.loop (pairΓ (.inl z) true) = (T (.inl z)).S.neg := (if_neg (by rw [b2]; norm_num)).trans (congrArg SmLoop.neg s2.symm)
    have k1 : 𝒪.sk (pairΓ (.inl z) false) = P.1.k := by rw [OrbitData.sk, a2, a3, one_mul]
    have k2 : 𝒪.sk (pairΓ (.inl z) true) = -P.1.k := by rw [OrbitData.sk, b2, b3, neg_one_mul]
    refine ⟨⟨(T _).at₁, (T _).nhd₁, (T _).J₁, (Subtype.ext (T _).S₁).trans l1.symm, (T _).chart₁.trans (by rw [c1, a1]; rfl), fun k m => ?_⟩,
      (T _).at₂, (T _).nhd₂, (T _).J₂, (Subtype.ext (T _).S₂).trans l2.symm, (T _).chart₂.trans (by rw [c2, b1]; rfl), fun k m => ?_⟩
    · have h1 := (hT (.inl z)).asy₁ k m
      rw [(T (.inl z)).at₁, a3, a4, k1]
      rw [c4] at h1; exact h1
    · have h1 := (hT (.inl z)).asy₂ k m
      rw [(T (.inl z)).at₂, b3, b4, k2]
      rw [c4] at h1
      refine h1.congr (s₁ := 0) fun p _ => ?_
      change _ - oG 𝒜 P.1 (μ.ψ z) (P.1.k * -p.2) = _
      rw [mul_neg, neg_mul]
  have key' : ∀ q : Bool × Fin M, G (nbΓ e q.1 q.2) (nbF e T q.1 q.2) := fun ⟨b, i⟩ => by
    cases b
    exacts [(key (e i)).2, (key (e i)).1]
  choose q hq using fun x (hx : x ∈ range fun q : Bool × Fin M => (nbΓ e q.1 q.2 : (endSystem δ X.hB).free.Γ)) => hx
  have key2 : ∀ x hx, G x (nbF e T (q x hx).1 (q x hx).2) := fun x hx => by
    have h1 := key' (q x hx)
    have h2 : nbΓ e (q x hx).1 (q x hx).2 = x := hq x hx
    generalize nbF e T (q x hx).1 (q x hx).2 = Θ at h1 ⊢
    rwa [h2] at h1
  obtain ⟨L, hL⟩ := EndFrames.exists_with (𝒪 := 𝒪) (𝒜 := 𝒜) (h := h.free) (range fun q : Bool × Fin M => (nbΓ e q.1 q.2 : (endSystem δ X.hB).free.Γ)) (fun x hx => nbF e T (q x hx).1 (q x hx).2)
    (fun x hx => (key2 x hx).1) (fun x hx => (key2 x hx).2.1) (fun x hx => (key2 x hx).2.2.1) (fun x hx => (key2 x hx).2.2.2.1) (fun x hx => (key2 x hx).2.2.2.2.1) (fun x hx => (key2 x hx).2.2.2.2.2)
  refine ⟨L, fun b i => ?_⟩
  have hx : nbΓ e b i ∈ range fun q : Bool × Fin M => (nbΓ e q.1 q.2 : (endSystem δ X.hB).free.Γ) := ⟨(b, i), rfl⟩
  rw [hL _ hx]
  obtain ⟨e1, e2⟩ := nbΓ_inj e (hq _ hx)
  rw [e1, e2]

/-! ## 3. One glued map -/

section Glued

attribute [local instance 2000] completeSpace_kerLoops

open Weyl

variable {e} {ℓ m : ℕ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hℓ : 2 ≤ ℓ) {𝔉 : OrbitFrames (δ.δ m) (ℓ + m)} {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 m) (hp : IsPairData μ 𝒪) (hT : ∀ j, IsFitted 𝒜 h (T j)) (hj : IsMarked μ T)
  {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} {κ : Type} (𝒢 : GluedMaps hk κ) (t : κ)
  [DecidableEq (endSystem δ X.hB).free.Γ] [Fintype (endSystem δ X.hB).free.Γ] [DecidableEq (𝒢.W' t).Γ] [Fintype (𝒢.W' t).Γ] [∀ i, DecidableEq (X.floorPart.free.sys i).Γ] [∀ i, Fintype (X.floorPart.free.sys i).Γ]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {al : SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))} {N : NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) al (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t)}
  (hτ : al.τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, al.τ.symm y = 𝒢.pr t y)

include hj in
/-- The part of the building outside the necks lies in the domain of the projection. -/
theorem GluedMaps.outer_subset (hR : ∀ i, 7 ≤ 𝒢.R e t i) (sub : ∀ b i, cap (nbF e T b i) (𝒢.R e t i - 6) ⊆ (nbF e T b i).U) :
    outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t)) := by
  refine (𝒢.neckGlue e T (fun j => ?_) hR sub).outer_sub
  rcases j with z | z
  · obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    obtain ⟨c1, c2, -⟩ := hj z P hP
    obtain ⟨m, hm⟩ := glTwist_iface (𝒢.dom t) z (𝒢.ne t _)
    refine ⟨-m, ?_⟩
    rw [hm, c1, c2, 𝒢.centre]; push_cast; ring
  · exact isEmptyElim z

include hτ in
/-- On the part of the glued surface away from the necks the glued map is the map of the building, with a shift which is constant on the floors. -/
theorem GluedMaps.eq_on (hsub : outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (𝒢.x t))) {y} (hy : y ∈ al.τ.source) (hy' : y ∉ (𝒢.W' t).pts) :
    𝒢.a' t y = X.B.a (al.τ y) + gluedShift (𝒢.x t).1 (flo X.hB (al.τ y)) ∧ 𝒢.u' t y = X.B.u (al.τ y) := by
  have h1 := al.τ.map_source hy
  have h2 : 𝒢.pr t (al.τ y) = y := (hτ.2 _).symm.trans (al.τ.left_inv hy)
  have h3 : al.τ y ∈ outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) := hτ.1 ▸ h1
  have h4 : al.τ y ∉ X.B.punct := fun hh => hy' ((al.pts y hy).2 (by rw [EndSystem.free_pts]; exact Or.inl hh))
  have h5 := 𝒢.outer_eq e T h3 (hsub h3) h4
  rw [h2] at h5
  exact ⟨h5.2, h5.1⟩

theorem isLocallyConstant_gluedShift (r : Fin X.B.top → ℝ) : IsLocallyConstant fun y => gluedShift r (flo X.hB y) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun y => ((IsLocallyConstant.iff_eventually_eq _).1 X.hB.floor_const y).mono fun _ hz => congrArg _ (Fin.ext hz)

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms of the chart with all their instances
include hB hT hτ in
/-- **The orientation of one glued map of a chart, read by a stabilization.** The orbit data `𝒪` have the fitted coordinates at the pairs, and the constants at the pairs are the averages `avgL`. The orders of the punctures are the words of the two floors of a joined building, and the order of its ends. A stabilization `𝒯` which reads each glued orientation as `𝒮` reads the orientation before the gluing also reads the orientation of the glued map as `𝒮`, in the coordinates of the two floors, reads the orientation of the matched operator, up to the exponent `j` of the two words. -/
theorem GluedMaps.read_floors (w₀ : N.Wide) (hR : ∀ i, 7 ≤ 𝒢.R e t i)
    {𝒪' : OrbitData (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t)} (hU' : 𝒪'.Uses 𝔉 m) (hϑ : ∀ i, Angle (al.τ.trans (𝒪.φ (N.allEnds.f i))) (𝒪'.φ i) 0)
    {β σ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)} (hβ : N.IsCst (isMatched_mapBundle 𝒜 h.free) hℓ β) {b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)}
    (hσ : (∀ k b i, ∀ y ∈ cap (nbF e T b i) (𝒢.R e t i - 6), sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m y (σ k) = 0) ∧ ∀ k, ∀ y ∈ al.τ.target, sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m y (σ k + β k) = b₀ y k)
    (hb : ∀ x ∈ (endSystem δ X.hB).free.pts, (∀ b i, x ≠ (nbF e T b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0)
    {T₁ : (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) (ℓ + m + 1) (fun i => ((framePairs_nbF e T m).pos i).le)}
    {T₂ : (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) (fun i => ((framePairs_nbF e T m).pos i).le)}
    (h₁ : N.GlueS (fun i => ((framePairs_nbF e T m).pos i).le) (isMatched_mapBundle 𝒜 h.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (weight_nbF e T m) hM (fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) ((framePairs_nbF e T m).pos i).le (T (e i)).S.2.2) β T₁)
    (h₂ : N.GlueF (fun i => ((framePairs_nbF e T m).pos i).le) hℓ (weight_nbF e T m) hM T₂)
    {c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)}
    (nr : Near T₁ T₂ (colsOp c₀ (floorSec 𝒜 h.free 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 (𝒢.smooth t) 𝒪'.hasOrbitEnds hℓ m) (antiAll (J := fun _ => sumCS (stdCS (n - 1))) (hδ := (fun i => ((framePairs_nbF e T m).pos i).le)) (S := fun i => (T (e i)).S) (framePairs_nbF e T m).pos (framePairs_nbF e T m).gap (ℓ + m))))
    {l : List (𝒢.W' t).Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {lw : ∀ i, List (X.floorPart.free.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i)
    {vb ub βb : Building H 3 (δ.δ 0).δ} {hv : vb.data.top = 0} {hub : ub.data.top = 0} {Mb : Building.PMatching vb ub} {bp : orbits H → Q}
    {fb : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hub Mb) βb} {db : Building.Deco bp vb} {db' : Building.Deco bp ub} {eb : Building.Deco bp βb} {φ : CylLetter (vb.dom.S ⊕ ub.dom.S) → βb.dom.S} (hφ : Building.IsLetters fb db db' φ) (he : (Building.freeWord Mb db db').map φ = eb.ends)
    {pt : (endSystem δ X.hB).free.Γ → βb.dom.S} (hi : Injective pt) {par : orbits H → ZMod 2} (hpar : ∀ y, ptPr 𝒪 𝔉 y = Building.ptPar par βb (pt y))
    (hx : ∀ i, βb.data.IsIface (pt (nbΓ e true i)) (pt (nbΓ e false i))) (hall : ∀ z z', βb.data.IsIface z z' → ∃ i, pt (nbΓ e true i) = z)
    (hlu : (lw true).map (fun y => pt (Partition.IsSplit.pt X.floorPart.free true y)) = (Building.uppWord Mb db db').map φ) (hll : (lw false).map (fun y => pt (Partition.IsSplit.pt X.floorPart.free false y)) = (Building.lowWord Mb db db').map φ) (hle : l.map (fun i => pt (N.allEnds.f i)) = eb.ends)
    {c₂ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 (h.free.restr (X.floorPart.free.sat true) (hU := X.floorPart.free.closed true))).sp ℓ hℓ) m)} {c₁ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 (h.free.restr (X.floorPart.free.sat false) (hU := X.floorPart.free.closed false))).sp ℓ hℓ) m)}
    (hc₀ : ∀ k, c₀ k = (isSplit_map 𝒜 h.free X.floorPart.free).formU hℓ m (c₂ k, c₁ k))
    {C₀ N₀ : Type*} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
    {𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) C₀ N₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h.free 𝒪.hasOrbitEnds hℓ m)))
    (h𝒮' : (𝒮.pull (stackExtE (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S)) ((isSplit_map 𝒜 h.free X.floorPart.free).secU (isMatched_mapBundle 𝒜 h.free) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m)) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((isSplit_map 𝒜 h.free X.floorPart.free).formU hℓ m))).Good
      (matchOp (rowOp c₁ (floorSec 𝒜 (h.free.restr (X.floorPart.free.sat false) (hU := X.floorPart.free.closed false)) (X.floorPart.free.orbits 𝒪 false).hasOrbitEnds hℓ m)) (rowOp c₂ (floorSec 𝒜 (h.free.restr (X.floorPart.free.sat true) (hU := X.floorPart.free.closed true)) (X.floorPart.free.orbits 𝒪 true).hasOrbitEnds hℓ m))))
    {Q' : FredholmOp ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m)} (q : Cpt (floorSec 𝒜 (𝒢.smooth t) 𝒪'.hasOrbitEnds hℓ m) Q') {𝒯 : Stab ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m) C₀ N₀} (g : 𝒯.Good Q')
    (hr : ∀ o, Stab.read g (tr q (totGlueOr nr isIso_antiAll o)) = Stab.read h𝒮 o) :
    ∃ j : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → βb.dom.S} {pt₁ : Γ₁ → βb.dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar par βb (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar par βb (pt₁ y))
        {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord Mb db db').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit Mb db db').map φ) (_ : l₁.map pt₁ = (Building.lowWord Mb db db').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit Mb db db').map φ)
        {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (j + (ku + kv)) = Building.faceSign Mb db db' par) ∧
      Stab.read g (sgn j (tr q (mapOr 𝒜 (𝒢.smooth t) hℓ hU' hl hl'))) = Stab.read h𝒮' (stackMatchOr (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)
        (extOr (isExt_rowOp c₂ _) (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)) (extOr (isExt_rowOp c₁ _) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _))) := by
  obtain ⟨L, hL⟩ := exists_endFrames_pairs e hp hT hj
  have hsub := 𝒢.outer_subset hj t hR N.sub
  have hZ : ∀ i, (N.allEnds.f i).1 ∈ al.τ.target ∩ interior {y | ∀ k, b₀ y k = 0} := fun i => by
    refine ⟨by have := al.τ.map_source (N.allEnds.mem i); rwa [N.allEnds.eq i] at this, mem_interior_iff_mem_nhds.2 (hb _ (Or.inl (N.allEnds.f i).2) fun b j => N.allEnds_ne i b j)⟩
  exact read_glued_letters (isLocallyConstant_gluedShift (𝒢.x t).1) (fun y hy hy' => (𝒢.eq_on t hτ hsub hy hy').1) (fun y hy hy' => (𝒢.eq_on t hτ hsub hy hy').2) hℓ hU L hL (fun i => (hp.nb e i).1) (fun i => (hp.nb e i).2.1) (fun i => (hp.nb e i).2.2)
    (hp.loops_eq e hj hU) (fun i => zero_notMem_loop 𝔉 _) w₀ hR hU' hϑ hβ hσ.1 (al.τ.open_target.inter isOpen_interior) hZ
    (fun y hy k => by
      have h1 := hσ.2 k y hy.1
      rw [interior_subset hy.2 k] at h1
      rw [_root_.add_apply, add_comm]; exact h1) rfl h₁ h₂ nr hl hl' X.floorPart.free hn hn' hφ he hi hpar hx hall hlu hll hle hc₀ h𝒮 h𝒮' q g hr

end Glued

/-! ## 4. All small parameters -/

section Family

attribute [local instance 2000] completeSpace_kerLoops

open Weyl

variable {e} {ℓ m : ℕ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hℓ : 2 ≤ ℓ) {𝔉 : OrbitFrames (δ.δ m) (ℓ + m)} {μ : Marking X} {𝒪 : OrbitData (endSystem δ X.hB).free J X.B.a X.B.u} (hU : 𝒪.Uses 𝔉 m) (hp : IsPairData μ 𝒪) (hT : ∀ j, IsFitted 𝒜 h (T j)) (hj : IsMarked μ T)
  {κ : Type}

omit [IsEmpty (FloorNode X.B)] in
/-- The necks of the family of a chart are long for small parameters. -/
theorem GluedMaps.tendsto_R {𝒢 : GluedMaps (agrees_cen X) κ} {w : κ → GlPar X} (hw : ∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t)) (i : Fin M) : Tendsto (fun t => 𝒢.R e t i) (comap w (𝓝 0)) atTop := by
  refine (tendsto_length (X := X) tendsto_comap (fun t => (hw t).1) (fun t => by rw [← (hw t).2]; exact 𝒢.dom t) (e i)).congr fun t => ?_
  rw [← (hw t).2]; rfl

set_option maxHeartbeats 3200000 in
-- the statement contains the spaces of sections and forms of the chart with all their instances
include hT in
/-- **The orientations of the glued maps near the centre of a chart**: `GluedMaps.read_floors` for all small parameters. The family is the one of `GluedMaps.IsGlued`, given by its members; `b₀` and `σ` are the constants and the shift of `exists_glued_chart_read`, whose conclusion is the hypothesis on the reading of the glued orientations. -/
theorem GluedMaps.eventually_read_floors {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} (𝒢 : GluedMaps hk κ) {F : Filter κ} (hR : ∀ i, Tendsto (fun t => 𝒢.R e t i) F atTop)
    [DecidableEq (endSystem δ X.hB).free.Γ] [Fintype (endSystem δ X.hB).free.Γ] [∀ t, DecidableEq (𝒢.W' t).Γ] [∀ t, Fintype (𝒢.W' t).Γ] [∀ i, DecidableEq (X.floorPart.free.sys i).Γ] [∀ i, Fintype (X.floorPart.free.sys i).Γ]
    {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)} (ho : ∀ t, HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t))
    (al : ∀ t, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t))
    (β : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (hβ : ∀ t, (N t).IsCst (isMatched_mapBundle 𝒜 h.free) hℓ (β t))
    (T₁ : ∀ t, (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) (ℓ + m + 1) (fun i => ((framePairs_nbF e T m).pos i).le))
    (T₂ : ∀ t, (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) (fun i => ((framePairs_nbF e T m).pos i).le))
    (h₁ : ∀ t, (N t).GlueS (fun i => ((framePairs_nbF e T m).pos i).le) (isMatched_mapBundle 𝒜 h.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (weight_nbF e T m) hM (fun i => avgL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) ((framePairs_nbF e T m).pos i).le (T (e i)).S.2.2) (β t) (T₁ t))
    (h₂ : ∀ t, (N t).GlueF (fun i => ((framePairs_nbF e T m).pos i).le) hℓ (weight_nbF e T m) hM (T₂ t))
    (nr : ∀ t, Near (T₁ t) (T₂ t) (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))
      (prodOp (crF m (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (isZeroOrder_mapTerm 𝒜 (𝒢.smooth t)) (hasFrame_glued 𝒜 (𝒢.smooth t) (ho t))) (antiAll (hδ := (fun i => ((framePairs_nbF e T m).pos i).le)) (S := fun i => (T (e i)).S) (framePairs_nbF e T m).pos (framePairs_nbF e T m).gap (ℓ + m))))
    (hτ : ∀ t, (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y)
    {b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} (hb : ∀ x ∈ (endSystem δ X.hB).free.pts, (∀ b i, x ≠ (nbF e T b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0)
    {σ : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)} (hσ : ∀ᶠ t in F, (𝒢.toGlued (c₀ := c₀) hB hℓ ho al N β hβ T₁ T₂ h₁ h₂ nr).IsShift b₀ σ t) :
    ∀ᶠ t in F, ∀ {𝒪' : OrbitData (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t)} (hU' : 𝒪'.Uses 𝔉 m) (_ : ∀ i, Angle ((al t).τ.trans (𝒪.φ ((N t).allEnds.f i))) (𝒪'.φ i) 0)
    {l : List (𝒢.W' t).Γ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) {lw : ∀ i, List (X.floorPart.free.sys i).Γ} (hn : ∀ i, (lw i).Nodup) (hn' : ∀ i y, y ∈ lw i)
    {vb ub βb : Building H 3 (δ.δ 0).δ} {hv : vb.data.top = 0} {hub : ub.data.top = 0} {Mb : Building.PMatching vb ub} {bp : orbits H → Q}
    {fb : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hub Mb) βb} {db : Building.Deco bp vb} {db' : Building.Deco bp ub} {eb : Building.Deco bp βb} {φ : CylLetter (vb.dom.S ⊕ ub.dom.S) → βb.dom.S} (hφ : Building.IsLetters fb db db' φ) (he : (Building.freeWord Mb db db').map φ = eb.ends)
    {pt : (endSystem δ X.hB).free.Γ → βb.dom.S} (hi : Injective pt) {par : orbits H → ZMod 2} (hpar : ∀ y, ptPr 𝒪 𝔉 y = Building.ptPar par βb (pt y))
    (hx : ∀ i, βb.data.IsIface (pt (nbΓ e true i)) (pt (nbΓ e false i))) (hall : ∀ z z', βb.data.IsIface z z' → ∃ i, pt (nbΓ e true i) = z)
    (hlu : (lw true).map (fun y => pt (Partition.IsSplit.pt X.floorPart.free true y)) = (Building.uppWord Mb db db').map φ) (hll : (lw false).map (fun y => pt (Partition.IsSplit.pt X.floorPart.free false y)) = (Building.lowWord Mb db db').map φ) (hle : l.map (fun i => pt ((N t).allEnds.f i)) = eb.ends)
    {c₂ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 (h.free.restr (X.floorPart.free.sat true) (hU := X.floorPart.free.closed true))).sp ℓ hℓ) m)} {c₁ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 (h.free.restr (X.floorPart.free.sat false) (hU := X.floorPart.free.closed false))).sp ℓ hℓ) m)}
    (hc₀ : ∀ k, c₀ k = (isSplit_map 𝒜 h.free X.floorPart.free).formU hℓ m (c₂ k, c₁ k))
    {C₀ N₀ : Type*} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀] [FiniteDimensional ℝ C₀] [CompleteSpace C₀] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [FiniteDimensional ℝ N₀] [CompleteSpace N₀]
    {𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) C₀ N₀} (h𝒮 : 𝒮.Good (colsOp c₀ (floorSec 𝒜 h.free 𝒪.hasOrbitEnds hℓ m)))
    (h𝒮' : (𝒮.pull (stackExtE (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S)) ((isSplit_map 𝒜 h.free X.floorPart.free).secU (isMatched_mapBundle 𝒜 h.free) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m)) ((ContinuousLinearEquiv.prodComm ℝ _ _).trans ((isSplit_map 𝒜 h.free X.floorPart.free).formU hℓ m))).Good
      (matchOp (rowOp c₁ (floorSec 𝒜 (h.free.restr (X.floorPart.free.sat false) (hU := X.floorPart.free.closed false)) (X.floorPart.free.orbits 𝒪 false).hasOrbitEnds hℓ m)) (rowOp c₂ (floorSec 𝒜 (h.free.restr (X.floorPart.free.sat true) (hU := X.floorPart.free.closed true)) (X.floorPart.free.orbits 𝒪 true).hasOrbitEnds hℓ m))))
    {Q' : FredholmOp ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m)} (q : Cpt (floorSec 𝒜 (𝒢.smooth t) 𝒪'.hasOrbitEnds hℓ m) Q') {𝒯 : Stab ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m) C₀ N₀} (g : 𝒯.Good Q')
    (hr : ∀ o, Stab.read g (tr q (totGlueOr (nr t) isIso_antiAll o)) = Stab.read h𝒮 o),
    ∃ j : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → βb.dom.S} {pt₁ : Γ₁ → βb.dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar par βb (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar par βb (pt₁ y))
        {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord Mb db db').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit Mb db db').map φ) (_ : l₁.map pt₁ = (Building.lowWord Mb db db').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit Mb db db').map φ)
        {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (j + (ku + kv)) = Building.faceSign Mb db db' par) ∧
      Stab.read g (sgn j (tr q (mapOr 𝒜 (𝒢.smooth t) hℓ hU' hl hl'))) = Stab.read h𝒮' (stackMatchOr (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)
        (extOr (isExt_rowOp c₂ _) (mapOr 𝒜 _ hℓ (hU.part true) (hn true) (hn' true)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _)) (extOr (isExt_rowOp c₁ _) (mapOr 𝒜 _ hℓ (hU.part false) (hn false) (hn' false)) (cstsOr (hp.loops_eq e hj hU) fun i => zero_notMem_loop 𝔉 _))) := by
  obtain ⟨R₁, hW⟩ := exists_wide (Φ := nbF e T) (J := fun _ => sumCS (stdCS (n - 1))) (FramePairs.eq_of_x (framePairs_nbF e T m) (nbF_ne e T))
  filter_upwards [hσ, eventually_all.2 fun i => (hR i).eventually_ge_atTop (max R₁ 7)] with t k1 k2
  intro 𝒪' hU' hϑ l hl hl' lw hn hn' vb ub βb hv hub Mb bp fb db db' eb φ hφ he pt hi par hpar hx hall hlu hll hle c₂ c₁ hc₀ C₀ N₀ _ _ _ _ _ _ _ _ 𝒮 h𝒮 h𝒮' Q' q 𝒯 g hr
  exact 𝒢.read_floors hB hℓ hU hp hT hj t (hτ t) (hW (N t) fun i => (le_max_left _ _).trans (k2 i)) (fun i => (le_max_right _ _).trans (k2 i)) hU' hϑ (hβ t) k1 hb (h₁ t) (h₂ t) (nr t) hl hl' hn hn' hφ he hi hpar hx hall hlu hll hle hc₀ h𝒮 h𝒮' q g hr

end Family

end Data

end SFT.Orientation
