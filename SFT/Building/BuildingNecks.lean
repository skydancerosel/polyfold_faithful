import SFT.Building.NeckPair
import SFT.Building.BuildingLinearized
import SFT.Building.MapSpaceExample

/-!
# The necks of a building: the patching on the whole surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, Definitions 18.19 and 18.21, Theorem 11.3 and Lectures 11.1 to 11.3;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

A building of all classes `(3 + m, δ_m)`, over any weight sequence, has a neck at each interface pair and at each node. All sections vanish at the punctures and nodal points here
(the system `EndSystem.free`); the asymptotic constants are finitely many further parameters.

* `IsBuilding.orbitEndAt_chart`, `IsBuilding.nodeEndAt_chart`: the ends in a given holomorphic coordinate.
* `isAsymptotic_free`: the operator on the sections which vanish at all punctures and nodal points has asymptotic forms.
* **`IsFilledNeck`**: the family consists of the filled operators `linFill` of the neck of an orbit, or of a node.
* `exists_pairing`: the nodal pairs with their orientation, the positive puncture first.
* **`IsBuilding.exists_patching`**: for each building there are trivializations at the ends of all necks, and families of filled operators, such that the linearized operator without gluing, which is
  sc-Fredholm, and these families have the patching data `Necks.Patch` on every level. By `NeckSystem.exists_uniform_inverse` and `NeckSystem.fredholmIndex_eventually_eq` the operators on the surface with
  all necks have uniform inverses modulo a finite-dimensional space, and a constant index, for small parameters: **`IsBuilding.exists_neck_inverses`**.
* `exists_necks_ellipsoid`: an example of height two with an interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. All points with weights as punctures -/

section Free

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

theorem CylEndAt.free {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q} (h : CylEndAt W J.Jtilde a u x φ A c q) : CylEndAt W.free J.Jtilde a u x φ A c q :=
  ⟨h.hol, h.smooth, h.per, h.eq, h.a_cls, h.u_cls⟩

theorem OrbitEndAt.free {φ : OpenPartialHomeomorph X.S ℂ} {ε c : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (h : OrbitEndAt W J a u x φ ε c P γ) : OrbitEndAt W.free J a u x φ ε c P γ :=
  ⟨h.sign, h.reeb, h.mem, h.adm, h.end_.free⟩

theorem EndSystem.IsSmoothCylMap.free (h : W.IsSmoothCylMap J.Jtilde a u) : W.free.IsSmoothCylMap J.Jtilde a u where
  smooth y hy := h.smooth y (by rwa [EndSystem.free_pts] at hy)
  punct x hx := by obtain ⟨φ, A, c, q, h1⟩ := h.exists_end hx; exact ⟨φ, A, c, q, h1.free⟩
  node x hx hΓ := absurd (by rwa [EndSystem.free_pts] at hx) hΓ
  pair _ _ h := absurd h (notMem_empty _)

variable (W) in
theorem mem_free_Γ : ∀ x ∈ W.free.pts, x ∈ W.free.Γ := fun x hx => by rwa [EndSystem.free_pts] at hx

/-- **The operator on the sections which vanish at all punctures and nodal points has asymptotic forms.** -/
theorem isAsymptotic_free [T2Space Q] (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) : (mapBundle 𝒜 h.free).IsAsymptotic (mapTerm 𝒜 a u) where
  punct x hx := by
    by_cases hΓ : x ∈ W.Γ
    · obtain ⟨φ, ε, c, P, γ, h1⟩ := ho x hΓ
      exact ⟨_, inferInstance, inferInstance, inferInstance, OrbitEndAt.asymForm 𝒜 h.free h1.free⟩
    · obtain ⟨k, ⟨Ψ⟩⟩ := EndSystem.EndBundle.exists_asymForm_node (isMatched_mapBundle 𝒜 h) (hasNodeLim_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hx hΓ
      exact ⟨_, inferInstance, inferInstance, inferInstance, ⟨{
        φ := Ψ.φ, hφ := Ψ.hφ, J₀ := Ψ.J₀, S := Ψ.S, symm := Ψ.symm, smooth_S := Ψ.smooth_S, gap := Ψ.gap, G := Ψ.G, L := Ψ.L, a := Ψ.a, smooth_G := Ψ.smooth_G, smooth_L := Ψ.smooth_L
        smooth_a := Ψ.smooth_a, per_G := Ψ.per_G, per_L := Ψ.per_L, per_a := Ψ.per_a, inv := Ψ.inv, lim_P := Ψ.lim_P, lim_K := Ψ.lim_K, lim_A := Ψ.lim_A, eq_S := Ψ.eq_S }⟩⟩
  node x hx hΓ := absurd (mem_free_Γ W x hx) hΓ

end Free

/-! ## 2. The ends of a building in given coordinates -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {d : WeightSequence J}

/-- **The end of a building of all classes at a puncture, in a given coordinate.** -/
theorem IsBuilding.orbitEndAt_chart [T2Space Q] (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite) {x : X.S} {P : orbits H} (hP : B.orbit x = some P) {ε : ℝ} (hε : IsEndSign ε)
    (hE : ∀ m, X.HasEnd (2 + m + 1) ((d.δ m).δ (some P)) ε P.1 B.a B.u x) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) :
    ∃ c γ, OrbitEndAt (B.ends d h) J B.a B.u x φ ε c P.1 γ := by
  have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y ∧ ContinuousAt B.u y := ((hB 0).eventually_punct x).mono fun y hy => (hB 0).continuousAt hy.1
  have hr : ∀ m, ∃ c, ∃ γ ∈ P.1.reps, X.EndRep (2 + m + 1) ((d.δ m).δ (some P)) ε P.1 B.a B.u φ c γ := fun m =>
    (hE m).read hε (by omega) ((d.δ m).pos _).le ((d.δ m).lt _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hφ
  obtain ⟨c, γ, hγ, h0⟩ := hr 0
  have hall : ∀ m, X.EndRep (2 + m + 1) ((d.δ m).δ (some P)) ε P.1 B.a B.u φ c γ := fun m => by
    obtain ⟨c', γ', hγ', h1⟩ := hr m
    obtain ⟨-, -, rfl, rfl⟩ := h0.unique (by omega) (by omega) hε hε hγ hγ' h1
    exact h1
  have hw : ∀ m, (B.ends d h).w m x = (d.δ m).δ (some P) := fun m => congrArg _ hP
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => ε * P.1.k * t := ContDiff.contMDiff (contDiff_const.mul contDiff_id)
  refine ⟨c, γ, hε, P.2, hγ, fun m => by rw [hw]; exact (d.δ m).admissible P, hφ, γ.2.smooth.comp hmul, fun t => by rw [hε.coe_add_one], fun t => ?_,
    fun k m => ?_, fun f hf k m => ?_⟩
  · have e1 := (P.2 γ hγ (ε * P.1.k * t) (mem_univ _)).hasMFDerivAt univ_mem
    have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ε * P.1.k * t) t ((1 : ℝ →L[ℝ] ℝ).smulRight (ε * (P.1.k : ℝ))) := by
      have := ((hasDerivAt_id t).const_mul (ε * (P.1.k : ℝ))).hasFDerivAt
      rw [mul_one] at this
      exact this.hasMFDerivAt
    have e3 := (e1.comp t e2).mfderiv
    have e4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.1.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1 =
        (ε * P.1.T) • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹)) := by
      refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) e3).trans ?_
      change ((1 : ℝ) • (ε * P.1.k : ℝ)) • P.1.minPeriod • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹)) = _
      rw [one_smul, smul_smul, mul_assoc, P.1.k_mul_minPeriod]
    have e5 := J.toCylJ.apply_reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))
    rw [e4, show ((0 : ℝ), (ε * P.1.T) • H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))) = (ε * P.1.T) • ((0 : ℝ), H.reeb (γ.1 ((ε * P.1.k * t : ℝ) : S¹))) by
      simp, map_smul]
    refine (congrArg (fun v => ((ε * P.1.T, 0) : ℝ × E) + (ε * P.1.T) • v) e5).trans ?_
    ext <;> simp
  · rw [hw]; exact p1WiEnd_all (w := fun m => (d.δ m).δ (some P)) (d.strictMono _) (fun m => (hall m).a_cls) k m ((d.δ m).pos _).le
  · rw [hw]; exact p1WiEnd_all (w := fun m => (d.δ m).δ (some P)) (d.strictMono _) (fun m => (hall m).u_cls f hf) k m ((d.δ m).pos _).le

/-- **The limit at a nodal point which is not a puncture, in a given coordinate.** -/
theorem IsBuilding.nodeEndAt_chart [T2Space Q] (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite) {x y : X.S} (hy : B.IsNode x y) (hp : x ∉ B.punct)
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : CylEndAt (B.ends d h) J.Jtilde B.a B.u x φ 0 (B.a x) fun _ => B.u x := by
  have hw : ∀ m, (B.ends d h).w m x = (d.δ m).δ none := fun m => congrArg _ (((hB 0).orbit_none x).2 hp)
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt B.a y ∧ ContinuousAt B.u y := ((hB 0).eventually_nhds hp).mono fun y hy => (hB 0).continuousAt hy.1
  refine ⟨hφ, contMDiff_const, fun _ => rfl, fun t => ?_, fun k m => ?_, fun f hf k m => ?_⟩
  · have e1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => B.u x) t : ℝ →L[ℝ] E) = 0 := mfderiv_const
    rw [e1, _root_.zero_apply]
    change ((0 : ℝ × E) + J.Jtilde (B.u x) 0) = 0
    rw [map_zero, add_zero]
  · rw [hw]
    refine p1WiEnd_all (w := fun m => (d.δ m).δ none) (d.strictMono _) (fun m => ?_) k m ((d.δ m).pos _).le
    obtain ⟨φ', hφ', h3⟩ := (NodedSurface.isClassNear_iff_exists ((d.δ m).pos _).le (hc.mono fun _ h => h.1)).1 ((hB m).nodal x y hy).1
    have h4 := NodedSurface.endClass_change hφ' hφ h3
    rw [EndClass] at h4
    simpa only [zero_mul, zero_add] using h4
  · rw [hw]
    refine p1WiEnd_all (w := fun m => (d.δ m).δ none) (d.strictMono _) (fun m => ?_) k m ((d.δ m).pos _).le
    obtain ⟨φ', hφ', h3⟩ := endClass_read_comp (by omega) ((d.δ m).pos _).le (hc.mono fun _ h => h.2) ((hB m).nodal x y hy).2.1 hf
    have h4 := NodedSurface.endClass_change (f := fun y => f (B.u y)) hφ' hφ h3
    rwa [EndClass] at h4

/-- **The nodal pairs with an orientation**: at an interface pair the positive puncture is the first point. -/
theorem exists_pairing {k : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ) : ∃ pt : X.nodes → Bool → X.S, (∀ e, s(pt e true, pt e false) = e.1) ∧
    (∀ e, B.IsIface (pt e true) (pt e false) ∨ B.IsNode (pt e true) (pt e false) ∧ ∀ b, pt e b ∉ B.punct) ∧ Injective fun p : X.nodes × Bool => pt p.1 p.2 := by
  have h1 : ∀ e : X.nodes, ∃ p : Bool → X.S, s(p true, p false) = e.1 ∧ (B.IsIface (p true) (p false) ∨ B.IsNode (p true) (p false) ∧ ∀ b, p b ∉ B.punct) := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases hx : x ∈ B.punct
      · rcases hB.floor_node x y he with h1 | h1 | h1
        · exfalso
          rcases hx with (hx | ⟨z, hz⟩) | (hx | ⟨z, hz⟩)
          · exact Set.disjoint_left.1 hB.free_nodal (Or.inr hx) ⟨_, he, Sym2.mem_mk_left _ _⟩
          · have := X.disjoint _ he _ hz.1 x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            obtain rfl := Sym2.congr_right.1 this
            have := hz.2; omega
          · exact Set.disjoint_left.1 hB.free_nodal (Or.inl (Or.inl hx)) ⟨_, he, Sym2.mem_mk_left _ _⟩
          · have := X.disjoint _ he _ hz.1 x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
            rw [Sym2.eq_swap (a := z)] at this
            obtain rfl := Sym2.congr_right.1 this
            have := hz.2; omega
        · exact ⟨fun b => if b then x else y, rfl, Or.inl h1⟩
        · exact ⟨fun b => if b then y else x, Sym2.eq_swap, Or.inl h1⟩
      · have hy := hB.partner_notMem he hx
        have hf : B.floor x = B.floor y := by
          rcases hB.floor_node x y he with h1 | h1 | h1
          · exact h1
          · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
          · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
        exact ⟨fun b => if b then x else y, rfl, Or.inr ⟨⟨he, hf⟩, fun b => by cases b; exacts [hy, hx]⟩⟩
  choose pt h2 h3 using h1
  refine ⟨pt, h2, h3, ?_⟩
  have hm : ∀ e b, pt e b ∈ e.1 := fun e b => by rw [← h2 e]; cases b; exacts [Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _]
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  change pt e b = pt e' b' at h
  obtain rfl : e = e' := Subtype.ext (X.disjoint _ e.2 _ e'.2 _ (hm e b) (h ▸ hm e' b'))
  have hne : pt e true ≠ pt e false := fun h' => X.not_diag _ e.2 (by rw [← h2 e, h']; exact rfl)
  cases b <;> cases b' <;> first | rfl | exact absurd h hne | exact absurd h.symm hne

end BuildingData

/-! ## 3. The filled operators of the necks -/

section Fill

variable [T2Space Q] {ι : Type} [Fintype ι] [DecidableEq ι] (J)

/-- **The family `L` consists of the filled operators of a neck**: at a periodic orbit, with the parameters `v = (r, p)` in the domain of the splicing, or at a node, with any smooth gluing
parameter `g(v)` and nodal value `b(v)`. In both cases `h₀` is a smooth element, and the data are those of `J̃` in a chart of `Q`. -/
inductive IsFilledNeck {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∀ (P : Type) [TopologicalSpace P] (_ : P) (_ : P → ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι))), Prop
  | orbit {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι)
      {𝒥 : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (hE : c₀.Extends J 𝒥) (p₀ : Par4)
      {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) :
      IsFilledNeck h0 hmono hℓ hβ ↥((c₀.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∩ (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀).C) ⟨0, zero_mem_neck c₀ γ.2 hA (k_ne_zero P) P.T_pos p₀⟩
        fun v => linFill (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀) (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh v
  | node {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {𝒥 : V × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥) {b : V → ι → ℝ}
      (hb : ContDiff ℝ ∞ b) {O : Set V} (hO : IsOpen O) {g : V → ℂ} (hg : ContDiffOn ℝ ∞ g O) (hg4 : ∀ p ∈ O, ‖g p‖ < 1 / 4) (hO0 : (0 : V) ∈ O) (hg0 : g 0 = 0)
      {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) {q₀ : Q} (hq : q₀ ∈ κ.source) (hb0 : b 0 = κ q₀) (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ (fun z => 𝒥 (0, z)) q)
      {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) :
      IsFilledNeck h0 hmono hℓ hβ ↥((Node.neck hJ hb hO hg hg4).D ∩ (Node.neck hJ hb hO hg hg4).C) ⟨0, hO0, mem_univ _⟩
        fun v => linFill (Node.neck hJ hb hO hg hg4) (Node.crData hJ hb) (Node.crData hJ hb) hℓ δ h0 hmono hβ hh v

end Fill

/-! ## 4. The patching for a building -/

namespace BuildingData

variable {K : Type} [Finite K] {Y : K → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {d : WeightSequence J}
  {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ} (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The neck of one pair.** -/
theorem IsBuilding.exists_neck [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (h : B.punct.Finite)
    {δ : ℕ → ℝ} (𝓔 : PairEnds (B.ends d h).free δ) (hp : B.IsIface (𝓔.x true) (𝓔.x false) ∨ B.IsNode (𝓔.x true) (𝓔.x false) ∧ ∀ b, 𝓔.x b ∉ B.punct)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) 𝓔 ι) (P : Type) (_ : TopologicalSpace P) (p₀ : P)
      (L : P → ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι))), IsFilledNeck J h0 hmono hℓ hβ P p₀ L ∧ NeckOpFamily 𝒯 p₀ L := by
  have hδ : ∀ m, δ m < 2 * Real.pi := fun m => by rw [← 𝓔.wt true m]; exact (B.ends d h).lt m _
  rcases hp with hp | ⟨hp, hpt⟩
  · obtain ⟨P, hP⟩ := (hB 0).exists_orbit (z := 𝓔.x true) (Or.inl (Or.inr ⟨_, hp⟩))
    have hP' : B.orbit (𝓔.x false) = some P := ((hB 0).orbit_iface _ _ hp).symm.trans hP
    obtain ⟨cx, γ₁, h1⟩ := IsBuilding.orbitEndAt_chart hB h hP (Or.inl rfl) (fun m => (hB m).end_pos _ (Or.inr ⟨_, hp⟩) P hP) (𝓔.disk true).hol
    obtain ⟨cy, γ₂, h2⟩ := IsBuilding.orbitEndAt_chart hB h hP' (Or.inr rfl) (fun m => (hB m).end_neg _ (Or.inr ⟨_, hp⟩) P hP') (𝓔.disk false).hol
    obtain ⟨m, ϑ, l1, l2⟩ := exists_phase h1.mem h1.mem h2.mem
    obtain ⟨c₀, e, 𝒥, e1, e2, e3, hA, hE⟩ := exists_orbitTube hn J P.2 h1.mem hι
    have q1 : ∀ t : ℝ, γ₁.1 ((1 * P.1.k * t : ℝ) : S¹) = γ₁.1 ((P.1.k * t + phX (cx, cy, m, ϑ) 0 : ℝ) : S¹) := fun t => by
      rw [l1, show phX (cx, cy, m, ϑ) 0 = m by simp [phX]]
    have q2 : ∀ t : ℝ, γ₂.1 ((-1 * P.1.k * t : ℝ) : S¹) = γ₁.1 ((P.1.k * (-t) + phY P.1.k (cx, cy, m, ϑ) 0 : ℝ) : S¹) := fun t => by
      rw [l2, show phY P.1.k (cx, cy, m, ϑ) 0 = m + (P.1.k : ℤ) * ϑ by simp [phY]]
    obtain ⟨𝒯, h₀, hh, hN⟩ := exists_orbitNeck 𝒜 (IsBuilding.isSmoothCylMap hB h).free 𝓔 hι h1.free h2.free h1.mem c₀ e1 e2 e3 hA hE (cx, cy, m, ϑ) q1 q2 h0 hmono hδ hℓ hβ
    exact ⟨𝒯, _, _, _, _, .orbit P.2 h1.mem c₀ hA hE (cx, cy, m, ϑ) hh, hN⟩
  · have hp' : B.IsNode (𝓔.x false) (𝓔.x true) := ⟨by rw [Sym2.eq_swap]; exact hp.1, hp.2.symm⟩
    have hu : B.u (𝓔.x false) = B.u (𝓔.x true) := ((hB 0).nodal _ _ hp').2.2.2
    have h1 := (IsBuilding.nodeEndAt_chart hB h hp (hpt true) (𝓔.disk true).hol).free
    have h2 := (IsBuilding.nodeEndAt_chart hB h hp' (hpt false) (𝓔.disk false).hol).free
    rw [hu] at h2
    obtain ⟨κ, J₀, hκ, hq, hJ, hc, hJ2⟩ := exists_pointChart (ι := ι) hι J (B.u (𝓔.x true))
    let O : Set (ℂ × (ι → ℝ)) := ball 0 (1 / 4) ×ˢ univ
    have hO : IsOpen O := isOpen_ball.prod isOpen_univ
    have hO0 : (0 : ℂ × (ι → ℝ)) ∈ O := ⟨mem_ball_self (by norm_num), mem_univ _⟩
    have s1 : ContDiff ℝ ∞ fun x : (ℂ × (ι → ℝ)) × (ι → ℝ) => J₀ x.2 := hJ.comp contDiff_snd
    have s2 : ContDiff ℝ ∞ fun p : ℂ × (ι → ℝ) => κ (B.u (𝓔.x true)) + p.2 := contDiff_const.add contDiff_snd
    have s3 : ContDiffOn ℝ ∞ (Prod.fst : ℂ × (ι → ℝ) → ℂ) O := contDiff_fst.contDiffOn
    have s4 : ∀ p ∈ O, ‖p.1‖ < 1 / 4 := fun p hp => mem_ball_zero_iff.1 hp.1
    have s5 : ∀ᶠ x in 𝓝 ((0 : ℂ × (ι → ℝ)), κ (B.u (𝓔.x true)) + (0 : ℂ × (ι → ℝ)).2), ∀ v, J₀ x.2 (J₀ x.2 v) = -v := by
      rw [Prod.snd_zero, add_zero]
      exact (continuous_snd.tendsto ((0 : ℂ × (ι → ℝ)), κ (B.u (𝓔.x true)))).eventually hJ2
    obtain ⟨𝒯, h₀, hh, hN⟩ := exists_nodeNeck 𝒜 (IsBuilding.isSmoothCylMap hB h).free 𝓔 s1 s2 hO s3 s4 h1 h2 hκ hq (by simp) hc s5 hO0 rfl h0 hmono hδ hℓ hβ
    exact ⟨𝒯, _, _, _, _, .node s1 s2 hO s3 s4 hO0 rfl hκ hq (by simp) hc hh, hN⟩

open Classical in
/-- **The patching for a building with all its necks.** Let the building be of class `(3 + m, δ_m)` for all `m`, `(δ_m)` any weight sequence. For the discs `𝔅` around the punctures and the nodal points
there are trivializations of the bundle at the two ends of every interface pair and every node, and for every pair the family of the filled operators of its neck, such that:
the linearized operator `D` on the sections which vanish at the punctures and nodal points is sc-Fredholm, and `D` and the families have the data `Necks.Patch` on every level. -/
theorem IsBuilding.exists_patching [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (𝔅 : BuildingDisks B) (h : B.punct.Finite)
    [Fintype (NodedSurface.sigma Y).nodes] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι) (h0 : ∀ e, 0 < 𝒮.δ e 0)
      (P : (NodedSurface.sigma Y).nodes → Type) (_ : ∀ e, TopologicalSpace (P e)) (p₀ : ∀ e, P e)
      (L : ∀ e, P e → ScOperator (pairSc (ℓ + 1) (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)) (pairSc ℓ (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι))),
      (∀ e, s((𝒮.𝓔 e).x true, (𝒮.𝓔 e).x false) = e.1 ∧ ∀ b, (𝒮.𝓔 e).φ b = 𝔅.chart ((𝒮.𝓔 e).x b)) ∧ (∀ e, IsFilledNeck J (h0 e) (𝒮.hmono e) hℓ hβ (P e) (p₀ e) (L e)) ∧
        (∀ e, NeckOpFamily (𝒮.𝒯 e) (p₀ e) (L e)) ∧
        ∀ (hM : (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).IsMatched), (∀ e, Nonempty (NeckMaps hM (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e))) ∧
          ∃ D : ScOperator (EndSystem.EndBundle.sec hM (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).sp ℓ hℓ),
            (∀ m v y, (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).ev hℓ m y (D m v) =
              (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).cr (mapTerm 𝒜 B.a B.u) (fun z => EndSystem.EndBundle.sev hM (hℓ.trans (Nat.le_succ ℓ)) m z v) y) ∧
            IsScFredholm D ∧ ∀ (M : ∀ e, NeckMaps hM (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e)) m, Nonempty ((𝒮.necks M L).Patch D p₀ m) := by
  obtain ⟨pt, a1, a2, a3⟩ := exists_pairing (hB 0)
  have hpt : ∀ e b, pt e b ∈ (NodedSurface.sigma Y).nodalPts := fun e b => ⟨e.1, e.2, by rw [← a1 e]; cases b; exacts [Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _]⟩
  have hpW : ∀ e b, pt e b ∈ (B.ends d h).pts := fun e b => ((hB 0).mem_pts h).2 (Or.inr (hpt e b))
  have horb : ∀ e b, B.orbit (pt e b) = B.orbit (pt e true) := fun e b => by
    cases b
    · rcases a2 e with h1 | ⟨-, h1⟩
      · exact ((hB 0).orbit_iface _ _ h1).symm
      · rw [((hB 0).orbit_none _).2 (h1 false), ((hB 0).orbit_none _).2 (h1 true)]
    · rfl
  let δ : (NodedSurface.sigma Y).nodes → ℕ → ℝ := fun e m => (d.δ m).δ (B.orbit (pt e true))
  have h0 : ∀ e, 0 < δ e 0 := fun e => (d.δ 0).pos _
  have hmono : ∀ e, StrictMono (δ e) := fun e => d.strictMono _
  let 𝓔 : ∀ e, PairEnds (B.ends d h).free (δ e) := fun e =>
    { x := pt e
      φ := fun b => 𝔅.chart (pt e b)
      mem := fun b => by rw [EndSystem.free_pts]; exact hpW e b
      disk := fun b => (𝔅.isDisk (hB 0) (hpW e b)).free
      disj := 𝔅.disjoint_disc (Or.inr (hpt e true)) (Or.inr (hpt e false)) fun h' => by have := a3 (a₁ := (e, true)) (a₂ := (e, false)) h'; simp at this
      wt := fun b m => congrArg (d.δ m).δ (horb e b) }
  choose 𝒯 P tP p₀ L hF hL using fun e => IsBuilding.exists_neck 𝒜 hn hι hB h (𝓔 e) (a2 e) (h0 e) (hmono e) hℓ hβ
  let 𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι :=
    { δ := δ
      h0 := fun e => (h0 e).le
      hmono := hmono
      𝓔 := 𝓔
      disj := fun e e' hne b b' => 𝔅.disjoint_disc (Or.inr (hpt e b)) (Or.inr (hpt e' b')) fun h' => hne (congrArg Prod.fst (a3 (a₁ := (e, b)) (a₂ := (e', b')) h'))
      𝒯 := 𝒯 }
  refine ⟨𝒮, h0, P, tP, p₀, L, fun e => ⟨a1 e, fun _ => rfl⟩, hF, hL, fun hM => ⟨fun e => nonempty_neckMaps hM (𝒯 e) hℓ _ _ (mem_free_Γ _), ?_⟩⟩
  have hA := isZeroOrder_mapTerm 𝒜 (IsBuilding.isSmoothCylMap hB h).free
  obtain ⟨D, hD⟩ := EndSystem.EndBundle.exists_crOp hM hA hℓ
  exact ⟨D, hD, (EndSystem.EndBundle.isScFredholm_of_ends hM hA hℓ (isAsymptotic_free 𝒜 (IsBuilding.isSmoothCylMap hB h) (IsBuilding.hasOrbitEnds hB h)) hD).1,
    fun M m => 𝒮.nonempty_patch M p₀ L hD (mem_free_Γ _) hL m⟩

open Classical in
/-- **Uniform inverses for a building with all its necks.** In the situation of `IsBuilding.exists_patching`, with `s = (ker D ⊕ X, im D ⊕ C)` a splitting of the operator without gluing: on every level the
operators `D + ∑ η'_e (L_e(p_e) - L_e(0)) ρ_e` on `X ⊕ C` are isomorphisms for `p` near `p₀`, the norms of the operators and of the inverses are bounded, and the index is that of `D`. -/
theorem IsBuilding.exists_neck_inverses [T2Space Q] (hn : 2 ≤ n) (hι : Fintype.card ι = finrank ℝ E) (hB : ∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) (𝔅 : BuildingDisks B) (h : B.punct.Finite)
    [Fintype (NodedSurface.sigma Y).nodes] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) (hM : (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).IsMatched) :
    ∃ (𝒮 : NeckSystem (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free) (mapTerm 𝒜 B.a B.u) (NodedSurface.sigma Y).nodes ι) (h0 : ∀ e, 0 < 𝒮.δ e 0)
      (P : (NodedSurface.sigma Y).nodes → Type) (_ : ∀ e, TopologicalSpace (P e)) (p₀ : ∀ e, P e)
      (L : ∀ e, P e → ScOperator (pairSc (ℓ + 1) (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)) (pairSc ℓ (𝒮.δ e) (𝒮.h0 e) (𝒮.hmono e) (Option ι)))
      (M : ∀ e, NeckMaps hM (𝒮.𝒯 e) hℓ (𝒮.h0 e) (𝒮.hmono e))
      (D : ScOperator (EndSystem.EndBundle.sec hM (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).sp ℓ hℓ)) (s : ScFredholmSplitting D),
      (∀ e, s((𝒮.𝓔 e).x true, (𝒮.𝓔 e).x false) = e.1 ∧ ∀ b, (𝒮.𝓔 e).φ b = 𝔅.chart ((𝒮.𝓔 e).x b)) ∧ (∀ e, IsFilledNeck J (h0 e) (𝒮.hmono e) hℓ hβ (P e) (p₀ e) (L e)) ∧
        (∀ m v y, (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).ev hℓ m y (D m v) =
          (mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).cr (mapTerm 𝒜 B.a B.u) (fun z => EndSystem.EndBundle.sev hM (hℓ.trans (Nat.le_succ ℓ)) m z v) y) ∧
        ∀ m, (∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : ((EndSystem.EndBundle.sec hM (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))).levelSub s.X m × ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).sp ℓ hℓ).levelSub s.C m)
            ≃L[ℝ] ((mapBundle 𝒜 (IsBuilding.isSmoothCylMap hB h).free).sp ℓ hℓ) m,
              (∀ q, e q = (𝒮.necks M L).op D p₀ p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ C ∧ ‖e.symm.toContinuousLinearMap‖ ≤ C) ∧
          ∀ᶠ p in 𝓝 p₀, ((𝒮.necks M L).op D p₀ p m).IsFredholm ∧ fredholmIndex ((𝒮.necks M L).op D p₀ p m) = fredholmIndex (D m) := by
  obtain ⟨𝒮, h0, P, tP, p₀, L, h1, h2, h3, h4⟩ := IsBuilding.exists_patching 𝒜 hn hι hB 𝔅 h hℓ hβ
  obtain ⟨h5, D, hD, ⟨s⟩, -⟩ := h4 hM
  have M := fun e => (h5 e).some
  exact ⟨𝒮, h0, P, tP, p₀, L, M, D, s, h1, h2, hD, fun m => ⟨𝒮.exists_uniform_inverse M p₀ L hD (mem_free_Γ _) h3 s m, 𝒮.fredholmIndex_eventually_eq M p₀ L hD (mem_free_Γ _) h3 ⟨s⟩ m⟩⟩

end BuildingData

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with irrational `b` there is a building of height two with an interface pair which satisfies all hypotheses of `IsBuilding.exists_patching` and
`IsBuilding.exists_neck_inverses`. -/
theorem exists_necks_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (K : Type) (_ : Finite K) (Y : K → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y)) (N : ℕ) (Φ : S3 → Fin N → ℝ),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ (∀ m, B.IsBuilding (2 + m + 1) (d.δ m).δ) ∧ Nonempty (BuildingDisks B) ∧ B.punct.Finite ∧ Nonempty (Ambient (ellCJ hb) Φ) ∧
        Fintype.card (Fin 3) = finrank ℝ R3 := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := towerBuilding (γ.1 0) 1 hγ le_rfl _
  have hl : ∀ m, α.data.IsBuilding (2 + m + 1) (d.δ m).δ := fun m => isBuilding_tower (γ.1 0) 1 hγ (by omega) (d.δ m).δ
  have hi : α.data.IsIface (cp 0 zeroS) (cp 1 inftyS) := (tower_iface P γ (γ.1 0) 1 _ _).2 ⟨0, rfl, rfl⟩
  obtain ⟨K, _, Y, ⟨e⟩⟩ := α.dom.exists_iso_sigma
  have hB : ∀ m, (α.data.pull e).IsBuilding (2 + m + 1) (d.δ m).δ := fun m => (hl m).pull e (by omega) (d.δ m).pos
  obtain ⟨𝔅, -⟩ := exists_buildingDisks (hB 0) (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := R3) (Q := S3)
  obtain ⟨x, hx⟩ := e.surjective (cp 0 zeroS)
  obtain ⟨y, hy⟩ := e.surjective (cp 1 inftyS)
  exact ⟨d, K, inferInstance, Y, _, N, _, rfl, ⟨⟨(x, y), (α.data.isIface_pull e x y).2 (by rw [hx, hy]; exact hi)⟩⟩, hB, ⟨𝔅⟩, (hB 0).finite_punct,
    SFT.Fredholm.exists_ambient (ellCJ hb) (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ)), by simp⟩

end SFT
