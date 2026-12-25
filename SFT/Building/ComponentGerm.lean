import SFT.Building.MovingPoints
import SFT.Building.SplitDeformation

/-!
# `φ_x` acts on each component by its own points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.4 and Section 9; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§2.1, Theorem 2.19.

Let the good deformation be chosen component by component (`IsSplit`), let `C` be a component of `S`, and `x = (x_z)` points near the marked points `z`, with `x_z = z` for
`z ∈ C`. Then `φ_{0,x} : (S, j, x) → (S, j(v'), z)` is the identity on `C`.

The proof: there is no gluing, since `φ_{0,x}` maps nodal points to nodal points, and `φ_{0,x}` fixes the nodal points, so that it maps `C` to `C`. Hence the map which is
`φ_{0,x}` on `C` and the identity off `C` is an isomorphism `α → (S, j(v'_C), z)`, where `v'_C` is the part of `v'` belonging to `C`. By the uniqueness of the germs it is the
identity.

* `cutDiffeo`: the diffeomorphism which is `ψ` on `C` and the identity off `C`.
* `exists_cutIso`: the isomorphism.
* `MovingGerm.eventually_nodes`: the behaviour at the nodal points.
* **`MovingGerm.eq_on_component`**, **`MovingGerm.inv_eq_on_component`**: the statement.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. Cutting a diffeomorphism -/

section Cut

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

theorem eventually_mem_of_isOpen {A : Type*} [TopologicalSpace A] {U : Set A} (hU : IsOpen U) {p : A} (hp : p ∈ U) : ∀ᶠ y in 𝓝 p, y ∈ U := hU.mem_nhds hp

open Classical in
/-- **The diffeomorphism which is `ψ` on `C` and the identity off `C`**, for an open and closed set `C` with `ψ(C) = C`. -/
def cutDiffeo (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞) {C : Set M} (hC : IsClopen C) (h : ∀ p, ψ p ∈ C ↔ p ∈ C) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞ where
  toFun p := if p ∈ C then ψ p else p
  invFun p := if p ∈ C then ψ.symm p else p
  left_inv p := by
    by_cases hp : p ∈ C
    · simp only [if_pos hp, if_pos ((h p).2 hp)]; exact ψ.symm_apply_apply p
    · simp only [if_neg hp]
  right_inv p := by
    by_cases hp : p ∈ C
    · have h1 : ψ.symm p ∈ C := (h _).1 (by rwa [ψ.apply_symm_apply])
      simp only [if_pos hp, if_pos h1]; exact ψ.apply_symm_apply p
    · simp only [if_neg hp]
  contMDiff_toFun p := by
    by_cases hp : p ∈ C
    · exact (ψ.contMDiff p).congr_of_eventuallyEq ((eventually_mem_of_isOpen hC.isOpen hp).mono fun y hy => if_pos hy)
    · exact (contMDiffAt_id (x := p)).congr_of_eventuallyEq ((eventually_mem_of_isOpen hC.compl.isOpen hp).mono fun y hy => if_neg hy)
  contMDiff_invFun p := by
    by_cases hp : p ∈ C
    · exact (ψ.symm.contMDiff p).congr_of_eventuallyEq ((eventually_mem_of_isOpen hC.isOpen hp).mono fun y hy => if_pos hy)
    · exact (contMDiffAt_id (x := p)).congr_of_eventuallyEq ((eventually_mem_of_isOpen hC.compl.isOpen hp).mono fun y hy => if_neg hy)

variable {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞} {C : Set M} (hC : IsClopen C) (h : ∀ p, ψ p ∈ C ↔ p ∈ C) {p : M}

theorem cutDiffeo_mem (hp : p ∈ C) : cutDiffeo ψ hC h p = ψ p := if_pos hp

theorem cutDiffeo_notMem (hp : p ∉ C) : cutDiffeo ψ hC h p = p := if_neg hp

theorem isHolDiffeo_cut {k k' k'' : AlmostComplexStructure E2 M} (hψ : IsHolDiffeo ψ k k') (h1 : ∀ y ∈ C, k''.J y = k'.J y) (h2 : ∀ y ∉ C, k''.J y = k.J y) :
    IsHolDiffeo (cutDiffeo ψ hC h) k k'' := fun p => by
  by_cases hp : p ∈ C
  · have e : (cutDiffeo ψ hC h : M → M) =ᶠ[𝓝 p] ψ := (eventually_mem_of_isOpen hC.isOpen hp).mono fun y hy => cutDiffeo_mem hC h hy
    have e1 : dg (cutDiffeo ψ hC h) p = dg ψ p := e.mfderiv_eq
    change (dg (cutDiffeo ψ hC h) p).comp (k.J p) = (k''.J (cutDiffeo ψ hC h p)).comp (dg (cutDiffeo ψ hC h) p)
    rw [e1, cutDiffeo_mem hC h hp, h1 _ ((h p).2 hp)]
    exact hψ p
  · have e : (cutDiffeo ψ hC h : M → M) =ᶠ[𝓝 p] id := (eventually_mem_of_isOpen hC.compl.isOpen hp).mono fun y hy => cutDiffeo_notMem hC h hy
    have e1 : dg (cutDiffeo ψ hC h) p = ContinuousLinearMap.id ℝ E2 := e.mfderiv_eq.trans mfderiv_id
    change (dg (cutDiffeo ψ hC h) p).comp (k.J p) = (k''.J (cutDiffeo ψ hC h p)).comp (dg (cutDiffeo ψ hC h) p)
    rw [e1, cutDiffeo_notMem hC h hp, h2 _ hp]
    rfl

end Cut

/-! ## 2. The isomorphism -/

variable {L : Type} {α : MarkedSurface L}

/-- The surface without gluing is `(S, k)`. -/
theorem exists_zeroIso {X : NodalSurface 0} (𝒟 : SmallDiskStructure X) {c : PlumbingPar X} (hc : c = 0) (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) :
    ∃ e : (withJ X k).Iso (𝒟.glueC c k hk), ∀ p, e.φ p = 𝒟.proj c p := by
  subst hc; exact ⟨glueZeroIso hk, fun _ => rfl⟩

theorem par_eq_zero {X : NodalSurface 0} {a : GluingPar X} (h : a.1 = 0) : GluingProfile.exponential.par a = 0 := by
  obtain rfl : a = 0 := Subtype.ext h
  exact GluingProfile.par_zero _

/-- **The isomorphism which is `φ` on `C` and the identity off `C`.** -/
theorem exists_cutIso {F : LocalFamily α} (hα : α.Admissible) {C : Set α.X.S} (hC : IsClopen C) {o o' o'' : F.O} (h0 : o.1.1 = 0) (h0' : o'.1.1 = 0) (h0'' : o''.1.1 = 0)
    {x : α.marks → α.X.S} (χ : MarkedSurface.Iso (domSurf .exponential (markLabel α) (movePar F o x)) (F.surf .exponential o'))
    (hx : ∀ i : α.marks, i.1 ∈ C → x i = i.1) (hx' : ∀ i : α.marks, i.1 ∉ C → x i ∉ C)
    (hn : ∀ p ∈ nodalPts α.X, χ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o') p)
    (hCC : ∀ p q, χ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o') q → (q ∈ C ↔ p ∈ C))
    (hj : ∀ y ∈ C, (F.𝔡.j o''.1.2).J y = (F.𝔡.j o'.1.2).J y) (hj' : ∀ y ∉ C, (F.𝔡.j o''.1.2).J y = (F.𝔡.j o.1.2).J y) :
    ∃ θ : MarkedSurface.Iso (F.surf .exponential o) (F.surf .exponential o''),
      (∀ p ∈ C, ∀ q, χ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o') q → θ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o'') q) ∧
      ∀ p ∉ C, θ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o'') p := by
  obtain ⟨e, he⟩ := exists_zeroIso F.𝒟 (c := F.c .exponential o) (par_eq_zero h0) (F.𝔡.j o.1.2) (F.agreesOn o)
  obtain ⟨e', he'⟩ := exists_zeroIso F.𝒟 (c := F.c .exponential o') (par_eq_zero h0') (F.𝔡.j o'.1.2) (F.agreesOn o')
  obtain ⟨e'', he''⟩ := exists_zeroIso F.𝒟 (c := F.c .exponential o'') (par_eq_zero h0'') (F.𝔡.j o''.1.2) (F.agreesOn o'')
  let Ψ : (withJ α.X (F.𝔡.j o.1.2)).Iso (withJ α.X (F.𝔡.j o'.1.2)) := (e.trans χ.1).trans e'.symm
  let ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.X.S α.X.S ∞ := Ψ.φ
  have h1 : ∀ p, χ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o') (ψ p) := fun p => by
    refine Eq.trans ?_ (he' (ψ p))
    refine Eq.trans ?_ (e'.φ.apply_symm_apply _).symm
    exact congrArg χ.φ (he p).symm
  have hinj : ∀ p q, F.𝒟.proj (F.c .exponential o') p = F.𝒟.proj (F.c .exponential o') q → p = q := fun p q h => e'.φ.injective ((he' p).trans (h.trans (he' q).symm))
  have h2 : ∀ p, ψ p ∈ C ↔ p ∈ C := fun p => hCC p _ (h1 p)
  have h3 : ∀ p ∈ nodalPts α.X, ψ p = p := fun p hp => hinj _ _ ((h1 p).symm.trans (hn p hp))
  let γ := cutDiffeo ψ hC h2
  have g1 : ∀ p ∈ C, γ p = ψ p := fun p hp => cutDiffeo_mem hC h2 hp
  have g2 : ∀ p ∉ C, γ p = p := fun p hp => cutDiffeo_notMem hC h2 hp
  let Γ : (withJ α.X (F.𝔡.j o.1.2)).Iso (withJ α.X (F.𝔡.j o''.1.2)) :=
    { φ := γ
      holo := isHolDiffeo_cut hC h2 (k := F.𝔡.j o.1.2) (k' := F.𝔡.j o'.1.2) (k'' := F.𝔡.j o''.1.2) Ψ.holo hj hj'
      marked := fun i => i.elim0
      nodes := by
        have a1 : ∀ e ∈ α.X.nodes, Sym2.map γ e = e := fun e he => by
          refine (Sym2.map_congr fun p hp => ?_).trans (congrFun Sym2.map_id e)
          by_cases hpC : p ∈ C
          · exact (g1 p hpC).trans (h3 p ⟨e, he, hp⟩)
          · exact g2 p hpC
        change Sym2.map γ '' α.X.nodes = α.X.nodes
        ext e; constructor
        · rintro ⟨e, he, rfl⟩; rwa [a1 e he]
        · exact fun he => ⟨e, he, a1 e he⟩ }
  let Θ : (F.surf .exponential o).X.Iso (F.surf .exponential o'').X := (e.symm.trans Γ).trans e''
  have h4 : ∀ p, Θ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o'') (γ p) := fun p => by
    refine Eq.trans ?_ (he'' (γ p))
    refine congrArg (fun y => e''.φ (γ y)) ?_
    exact (congrArg e.φ.symm (he p).symm).trans (e.φ.symm_apply_apply p)
  have h5 : ∀ l, ψ '' (x '' {i | markLabel α i = l}) = α.P l := fun l => by
    have a1 : χ.φ '' (F.𝒟.proj (F.c .exponential o) '' (x '' {i | markLabel α i = l})) = F.𝒟.proj (F.c .exponential o') '' α.P l := χ.2 l
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, h⟩ := a1.subset (mem_image_of_mem _ (mem_image_of_mem _ hp))
      rwa [hinj _ _ ((h1 p).symm.trans h.symm)]
    · intro hq
      obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := a1.symm.subset (mem_image_of_mem _ hq)
      exact ⟨p, hp, hinj _ _ ((h1 p).symm.trans h)⟩
  have h6 : ∀ l, γ '' α.P l = α.P l := fun l => by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases hpC : p ∈ C
      · obtain ⟨i, hi, rfl⟩ := (image_markLabel hα l).symm.subset hp
        rw [g1 _ hpC, ← h5 l]
        exact ⟨_, ⟨i, hi, hx i hpC⟩, rfl⟩
      · rwa [g2 _ hpC]
    · intro hq
      by_cases hqC : q ∈ C
      · obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (h5 l).symm.subset hq
        have hi' : i.1 ∈ C := by by_contra h; exact hx' i h ((h2 _).1 hqC)
        have h7 : i.1 ∈ α.P l := hi ▸ mem_markLabel α i
        refine ⟨i.1, h7, ?_⟩
        rw [g1 _ hi', hx i hi']
      · exact ⟨q, hq, g2 _ hqC⟩
  refine ⟨⟨Θ, fun l => ?_⟩, fun p hp q hq => ?_, fun p hp => ?_⟩
  · change Θ.φ '' (F.𝒟.proj (F.c .exponential o) '' α.P l) = F.𝒟.proj (F.c .exponential o'') '' α.P l
    ext ζ; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨γ p, (h6 l).subset (mem_image_of_mem _ hp), (h4 p).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (h6 l).symm.subset hq
      exact ⟨_, ⟨p, hp, rfl⟩, h4 p⟩
  · refine (h4 p).trans ?_
    rw [g1 p hp, hinj _ _ ((h1 p).symm.trans hq)]
  · exact (h4 p).trans (congrArg _ (g2 p hp))

/-! ## 3. The germ without gluing -/

namespace MovingGerm

variable {F : LocalFamily α} (g : MovingGerm F)

theorem toPlumbing_at {X : NodalSurface 0} {c : PlumbingPar X} (h : ∀ x, c.at' x = 0) : c = 0 := Subtype.ext (funext fun n => by
  obtain ⟨x, hx⟩ := exists_nodeOf (X := X) n
  have := h x
  rw [PlumbingPar.at', hx] at this
  exact this)

/-- **The nodal points**: if `a = 0`, then `a' = 0` for `(a', v') = μ(a, v, x)`, and `φ_{o,x}` fixes the nodal points. -/
theorem eventually_nodes [Fintype α.marks] : ∀ᶠ w in 𝓝 (moveZero F), (moveO F w).1.1 = 0 → (g.μ (moveTau F w)).1.1 = 0 ∧
    ∀ p ∈ nodalPts α.X, g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) p := by
  have hfin : Finite (nodalPts α.X) := finite_nodalPts α.X
  have h0 : GluingProfile.exponential.par (moveTau F (moveZero F)).1 = 0 := par_eq_zero (by rw [moveTau_zero]; rfl)
  have h1 : ∀ x : nodalPts α.X, ∀ᶠ w in 𝓝 (moveZero F), (moveO F w).1.1 = 0 → (F.c .exponential (g.μ (moveTau F w))).at' x = 0 ∧
      g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) x.1) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) x.1 := fun x => by
    obtain ⟨y, hy, -⟩ := g.smoothIsoAt.self_of_nhds.nodes x (by change (GluingProfile.exponential.par (moveTau F (moveZero F)).1).at' x = 0; rw [h0]; rfl)
    have hyx : y = x := by
      have a1 := hy.node
      have a2 : g.φ (moveTau F (moveZero F)) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F (moveZero F)).1) x.1) =
          F.𝒟.proj (F.c .exponential (g.μ (moveTau F (moveZero F)))) x.1 := by
        rw [moveTau_zero]
        refine g.ident.self_of_nhds.2 x.1 ?_
        have : F.c .exponential (0 : F.O) = 0 := par_eq_zero rfl
        rw [this]; exact fun _ h => absurd rfl h
      have a3 : F.c .exponential (g.μ (moveTau F (moveZero F))) = 0 := par_eq_zero (by rw [moveTau_zero, g.μ_zero]; rfl)
      obtain ⟨e, he⟩ := exists_zeroIso F.𝒟 a3 α.X.j agreesOn_j
      have a4 : e.φ y.1 = e.φ x.1 := (he _).trans ((a1.symm.trans a2).trans (he _).symm)
      exact Subtype.ext (e.φ.injective a4)
    subst hyx
    obtain ⟨A, B, U, ρ, hρ, -, -, -, -, -, -, h⟩ := hy
    refine h.mono fun w hw ha => ?_
    have b1 : (GluingProfile.exponential.par (moveTau F w).1).at' y = 0 := by
      rw [show GluingProfile.exponential.par (moveTau F w).1 = 0 from par_eq_zero ha]; rfl
    have b2 := (hw.2 0 (by simpa using hρ) fun h1 => absurd b1 h1).2.2.2
    refine ⟨hw.1.trans (by rw [show (moveTau F w).1.toPlumbing.at' y = 0 from b1, zero_mul]), ?_⟩
    simp only [neckFactor, zero_mul, pt_zero] at b2
    exact b2
  filter_upwards [eventually_all.2 h1] with w hw ha
  refine ⟨?_, fun p hp => (hw ⟨p, hp⟩ ha).2⟩
  have h2 : F.c .exponential (g.μ (moveTau F w)) = 0 := toPlumbing_at fun x => (hw x ha).1
  have h3 : F.a (g.μ (moveTau F w)) = 0 := GluingProfile.exponential.par_injective (h2.trans (GluingProfile.par_zero _).symm)
  exact congrArg Subtype.val h3

/-- **The points near `C` are mapped to `C`**: if there is no gluing, `φ_{o,x}` maps the component `C` to itself. -/
theorem eventually_component [Fintype α.marks] (x₁ : α.X.S) : ∀ᶠ w in 𝓝 (moveZero F), (moveO F w).1.1 = 0 → ∀ p q,
    g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) q →
      (q ∈ connectedComponent x₁ ↔ p ∈ connectedComponent x₁) := by
  have : LocallyConnectedSpace α.X.S := ChartedSpace.locallyConnectedSpace E2 α.X.S
  -- a point of `C` which is mapped to `C`
  have h1 : ∀ᶠ w in 𝓝 (moveZero F), (moveO F w).1.1 = 0 → ∃ p ∈ connectedComponent x₁, ∃ q ∈ connectedComponent x₁,
      g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) q := by
    by_cases hx : x₁ ∈ F.𝒟.union
    · obtain ⟨n, hn⟩ := mem_union.1 hx
      have h2 : n.1 ∈ connectedComponent x₁ := (isPreconnected_cdisk n).subset_connectedComponent hn (self_mem_cdisk n zero_le_one)
      exact g.eventually_nodes.mono fun w hw ha => ⟨n.1, h2, n.1, h2, (hw ha).2 _ n.2⟩
    · obtain ⟨Φ, a1, a2, a3⟩ := g.exists_lift hx
      have hι : ContinuousAt (fun w : MoveSpace F => (w, x₁)) (moveZero F) := continuousAt_id.prodMk continuousAt_const
      have h3 : ContinuousAt (fun w : MoveSpace F => Φ (w, x₁)) (moveZero F) := ContinuousAt.comp (f := fun w : MoveSpace F => (w, x₁)) a1.self_of_nhds.continuousAt hι
      have h4 : ∀ᶠ w in 𝓝 (moveZero F), Φ (w, x₁) ∈ connectedComponent x₁ :=
        h3.eventually (isOpen_connectedComponent.mem_nhds (show Φ (moveZero F, x₁) ∈ connectedComponent x₁ by rw [a2]; exact mem_connectedComponent))
      filter_upwards [h4, hι.eventually a3] with w b1 b2 _
      exact ⟨x₁, mem_connectedComponent, _, b1, b2.2.symm⟩
  have h5 : ∀ᶠ w in 𝓝 (moveZero F), IsSmoothGermAt .exponential (markLabel α) F g.μ g.φ (moveTau F w) :=
    (eventually_smoothInto_moveTau F).self_of_nhds.continuousAt.eventually (by rw [moveTau_zero]; exact g.smooth)
  filter_upwards [h1, h5, g.eventually_nodes] with w a1 a2 a3 ha p q hpq
  obtain ⟨χ, hχ⟩ := a2.iso
  obtain ⟨e, he⟩ := exists_zeroIso F.𝒟 (c := F.c .exponential (moveO F w)) (par_eq_zero ha) (F.𝔡.j (moveO F w).1.2) (F.agreesOn _)
  obtain ⟨e', he'⟩ := exists_zeroIso F.𝒟 (c := F.c .exponential (g.μ (moveTau F w))) (par_eq_zero (a3 ha).1) (F.𝔡.j (g.μ (moveTau F w)).1.2) (F.agreesOn _)
  let ψ : α.X.S ≃ₜ α.X.S := (((e.trans χ.1).trans e'.symm).φ).toHomeomorph
  have b1 : ∀ p q, g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) q → ψ p = q := fun p q h => by
    have c1 : χ.φ (e.φ p) = e'.φ q := (congrArg χ.φ (he p)).trans ((hχ _).trans (h.trans (he' q).symm))
    exact (congrArg e'.φ.symm c1).trans (e'.φ.symm_apply_apply q)
  obtain ⟨p₀, hp₀, q₀, hq₀, h6⟩ := a1 ha
  have b2 : ψ p₀ = q₀ := b1 _ _ h6
  have b3 : connectedComponent p₀ = connectedComponent x₁ := (connectedComponent_eq hp₀).symm
  have b4 : connectedComponent q₀ = connectedComponent x₁ := (connectedComponent_eq hq₀).symm
  have b5 : ψ p = q := b1 _ _ hpq
  constructor
  · intro h
    have c1 := ψ.symm.continuous.image_connectedComponent_subset q₀ (mem_image_of_mem _ (show q ∈ connectedComponent q₀ by rwa [b4]))
    rwa [← b5, ← b2, ψ.symm_apply_apply, ψ.symm_apply_apply, b3] at c1
  · intro h
    have c1 := ψ.continuous.image_connectedComponent_subset p₀ (mem_image_of_mem _ (show p ∈ connectedComponent p₀ by rwa [b3]))
    rwa [b5, b2, b4] at c1

theorem proj_injective_of_zero {o : F.O} (h : o.1.1 = 0) {p q : α.X.S} (hpq : F.𝒟.proj (F.c .exponential o) p = F.𝒟.proj (F.c .exponential o) q) : p = q := by
  obtain ⟨e, he⟩ := exists_zeroIso F.𝒟 (c := F.c .exponential o) (par_eq_zero h) (F.𝔡.j o.1.2) (F.agreesOn _)
  exact e.φ.injective ((he p).trans (hpq.trans (he q).symm))

theorem mem_dom_of_zero {o : F.O} (h : o.1.1 = 0) (p : α.X.S) : p ∈ F.𝒟.dom (F.c .exponential o) := by
  rw [show F.c .exponential o = 0 from par_eq_zero h]; exact fun _ h => absurd rfl h

/-- **`φ_x` acts on each component by its own points**: if the deformation is chosen component by component and `x_z = z` for the marked points `z` of the component `C`, then
`φ_{0,x}` is the identity on `C`. -/
theorem eq_on_component [Fintype α.marks] (hF : IsUniformizing .exponential F) (hsp : IsSplit F.𝔡) (x₁ : α.X.S) : ∀ᶠ w in 𝓝 (moveZero F), w.1 = 0 →
    (∀ i : α.marks, i.1 ∈ connectedComponent x₁ → w.2 i = movePtZero α i) → ∀ p ∈ connectedComponent x₁,
      g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) p := by
  have : LocallyConnectedSpace α.X.S := ChartedSpace.locallyConnectedSpace E2 α.X.S
  have hC : IsClopen (connectedComponent x₁) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨P, hP⟩ := hsp x₁
  have hτ : ContinuousAt (moveTau F) (moveZero F) := (eventually_smoothInto_moveTau F).self_of_nhds.continuousAt
  have hg : ∀ᶠ w in 𝓝 (moveZero F), IsSmoothGermAt .exponential (markLabel α) F g.μ g.φ (moveTau F w) := hτ.eventually (by rw [moveTau_zero]; exact g.smooth)
  have hμ : ContinuousAt (fun w => g.μ (moveTau F w)) (moveZero F) := ContinuousAt.comp (g := g.μ) hg.self_of_nhds.continuousAt hτ
  have hμ0 : g.μ (moveTau F (moveZero F)) = 0 := by rw [moveTau_zero, g.μ_zero]
  let q : MoveSpace F → F.Param := fun w => (0, P (g.μ (moveTau F w)).1.2)
  have hq : ContinuousAt q (moveZero F) :=
    continuousAt_const.prodMk (P.continuous.continuousAt.comp (continuousAt_snd.comp (continuous_subtype_val.continuousAt.comp hμ)))
  have hq0 : q (moveZero F) = 0 := by
    change ((0 : α.X.nodes → ℂ), P (g.μ (moveTau F (moveZero F))).1.2) = 0
    rw [hμ0]; exact Prod.ext rfl (map_zero P)
  have hqO : ∀ᶠ w in 𝓝 (moveZero F), q w ∈ F.O := hq.eventually (F.isOpen_O.mem_nhds (by rw [hq0]; exact F.zero_mem))
  let G : Set (MoveSpace F) := {w | w.1 = 0 ∧ (∀ i : α.marks, i.1 ∈ connectedComponent x₁ → w.2 i = movePtZero α i) ∧ q w ∈ F.O}
  let t₀ : G := ⟨moveZero F, rfl, fun _ _ => rfl, hqO.self_of_nhds⟩
  let μ' : G → F.O := fun t => ⟨q t.1, t.2.2.2⟩
  have hv : ContinuousAt (Subtype.val : G → MoveSpace F) t₀ := continuous_subtype_val.continuousAt
  have hO : ∀ t : G, (moveO F t.1).1 = 0 := fun t => by
    rw [moveO_eq F (show t.1.1 ∈ F.O by rw [t.2.1]; exact F.zero_mem)]; exact t.2.1
  have hO1 : ∀ t : G, (moveO F t.1).1.1 = 0 := fun t => congrArg Prod.fst (hO t)
  -- the isomorphisms
  let R : ∀ t : G, MarkedSurface.Iso (F.surf .exponential (moveO F t.1)) (F.surf .exponential (μ' t)) → Prop := fun t θ =>
    (∀ p ∈ connectedComponent x₁, ∀ y, g.φ (moveTau F t.1) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F t.1).1) p) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F t.1))) y →
      θ.φ (F.𝒟.proj (F.c .exponential (moveO F t.1)) p) = F.𝒟.proj (F.c .exponential (μ' t)) y) ∧
    ∀ p ∉ connectedComponent x₁, θ.φ (F.𝒟.proj (F.c .exponential (moveO F t.1)) p) = F.𝒟.proj (F.c .exponential (μ' t)) p
  have hR : ∀ᶠ t in 𝓝 t₀, ∃ θ, R t θ := by
    have h1 : ∀ᶠ w in 𝓝 (moveZero F), ∀ i : α.marks, i.1 ∉ connectedComponent x₁ → movePt α w.2 i ∉ connectedComponent x₁ := eventually_all.2 fun i => by
      by_cases hi : i.1 ∈ connectedComponent x₁
      · exact Eventually.of_forall fun _ h => absurd hi h
      · have h2 : ContinuousAt (fun w => (moveTau F w).2.2 i) (moveZero F) := ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.comp hτ
        have h3 : (moveTau F (moveZero F)).2.2 i = i.1 := by rw [moveTau_zero]; rfl
        exact (h2.eventually (hC.compl.isOpen.mem_nhds (show (moveTau F (moveZero F)).2.2 i ∈ _ by rw [h3]; exact hi))).mono fun w hw _ => hw
    filter_upwards [hv.eventually h1, hv.eventually hg, hv.eventually g.eventually_nodes, hv.eventually (g.eventually_component x₁)] with t a1 a2 a3 a4
    obtain ⟨χ, hχ⟩ := a2.iso
    obtain ⟨θ, h4, h5⟩ := exists_cutIso hF.adm hC (o := moveO F t.1) (o' := g.μ (moveTau F t.1)) (o'' := μ' t) (hO1 t) (a3 (hO1 t)).1 rfl χ
      (fun i hi => (congrArg (chartAt E2 i.1).symm (t.2.2.1 i hi)).trans (congrFun (movePt_zero α) i)) a1
      (fun p hp => (hχ _).trans ((a3 (hO1 t)).2 p hp)) (fun p y h => a4 (hO1 t) p y ((hχ _).symm.trans h))
      (fun y hy => ((hP _ (F.v_mem _)).1 y hy).symm) fun y hy => ((hP _ (F.v_mem _)).2 y hy).trans (by
        rw [show (moveO F t.1).1.2 = 0 from congrArg Prod.snd (hO t), F.𝔡.j_zero])
    exact ⟨θ, fun p hp y h => h4 p hp y ((hχ _).trans h), h5⟩
  classical
  let f' : ∀ t : G, F.𝒟.Glued (F.c .exponential (moveO F t.1)) → F.𝒟.Glued (F.c .exponential (μ' t)) := fun t ζ =>
    if h : ∃ θ, R t θ then h.choose.φ ζ else F.𝒟.proj (F.c .exponential (μ' t)) x₁
  have hf' : ∀ᶠ t in 𝓝 t₀, ∃ θ, R t θ ∧ ∀ ζ, f' t ζ = θ.φ ζ := hR.mono fun t h => ⟨h.choose, h.choose_spec, fun ζ => dif_pos h⟩
  have cO : ContinuousAt (fun t : G => moveO F t.1) t₀ := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    exact continuousAt_const.congr (Eventually.of_forall fun t => (hO t).symm)
  have cμ' : ContinuousAt μ' t₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.comp (f := (Subtype.val : G → MoveSpace F)) (g := q) (x := t₀) hq hv)
  have hid : CoreContinuousAt F.𝒟 F.𝒟 (F.c .exponential) (F.c .exponential) (fun _ ζ => ζ) (moveO F t₀.1) :=
    (coreSmoothAt_id F.𝒟 (Subtype.val : F.O → F.Param) (F.continuous_c .exponential).continuousAt).coreContinuousAt continuousAt_subtype_val
  have hpt : ∀ p ∉ F.𝒟.union, g.φ (moveTau F (moveZero F)) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F (moveZero F)).1) p) =
      F.𝒟.proj (F.c .exponential (g.μ (moveTau F (moveZero F)))) p := fun p _ => by
    rw [moveTau_zero]; exact g.ident.self_of_nhds.2 p (mem_dom_of_zero rfl p)
  have key := hF.germ_unique (T := G) (t₀ := t₀) (𝒟' := F.𝒟) (c' := fun t => F.c .exponential (moveO F t.1)) (μ := fun t => moveO F t.1) (μ' := μ')
    (f := fun _ ζ => ζ) (f' := f') cO cμ' (hid.pullback (s := fun t : G => moveO F t.1) cO) (fun p₀ _ hn => by
      by_cases hp : p₀ ∈ connectedComponent x₁
      · obtain ⟨Φ, a1, a2, a3⟩ := (hg.self_of_nhds.coreContinuousAt.pullback (s := fun t : G => moveTau F t.1) (ContinuousAt.comp (f := (Subtype.val : G → MoveSpace F)) (g := moveTau F) (x := t₀) hτ hv)) p₀
          (mem_dom_of_zero (o := moveO F (moveZero F)) (hO1 t₀) p₀) hn
        refine ⟨Φ, a1, a2, ?_⟩
        filter_upwards [a3, continuousAt_fst.eventually hf', continuousAt_snd.eventually (hC.isOpen.mem_nhds hp)] with z b1 b2 b3
        obtain ⟨θ, c1, c2⟩ := b2
        exact ⟨mem_dom_of_zero rfl _, ((c2 _).trans (c1.1 z.2 b3 _ b1.2.symm)).symm⟩
      · refine ⟨Prod.snd, continuousAt_snd, hn, ?_⟩
        filter_upwards [continuousAt_fst.eventually hf', continuousAt_snd.eventually (hC.compl.isOpen.mem_nhds hp)] with z b2 b3
        obtain ⟨θ, c1, c2⟩ := b2
        exact ⟨mem_dom_of_zero rfl _, ((c2 _).trans (c1.2 z.2 b3)).symm⟩)
    (hf'.mono fun t ⟨θ, _, h2⟩ => ⟨θ, fun ζ => (h2 ζ).symm⟩) (fun p hp => by
      refine ⟨p, mem_dom_of_zero (hO1 t₀) p, fun hn => hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩), rfl, ?_⟩
      obtain ⟨θ, c1, c2⟩ := hf'.self_of_nhds
      refine (c2 _).trans ?_
      by_cases hpC : p ∈ connectedComponent x₁
      · exact c1.1 p hpC p (hpt p hp)
      · exact c1.2 p hpC)
  obtain ⟨U, hU, hUs⟩ := (mem_nhds_subtype _ _ _).1 (key.and hf')
  filter_upwards [hU, hqO, g.eventually_nodes] with w a1 a2 a3 h1 h2 p hp
  obtain ⟨⟨-, b2⟩, θ, c1, c2⟩ := hUs (show (⟨w, h1, h2, a2⟩ : G) ∈ _ from a1)
  have b3 := b2 _ p (mem_dom_of_zero (hO1 ⟨w, h1, h2, a2⟩) p) rfl
  obtain ⟨y, -, hy⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential (g.μ (moveTau F w)))) (g.φ (moveTau F w) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p))
  have b4 := (c2 _).trans (c1.1 p hp y hy.symm)
  have b5 : p = y := proj_injective_of_zero (o := μ' ⟨w, h1, h2, a2⟩) rfl (b3.symm.trans b4)
  rw [b5] at hy ⊢
  exact hy.symm

/-- **The same for `φ_x⁻¹`.** -/
theorem inv_eq_on_component [Fintype α.marks] (hF : IsUniformizing .exponential F) (hsp : IsSplit F.𝔡) (x₁ : α.X.S) : ∀ᶠ w in 𝓝 (moveZero F), w.1 = 0 →
    (∀ i : α.marks, i.1 ∈ connectedComponent x₁ → w.2 i = movePtZero α i) → ∀ p ∈ connectedComponent x₁,
      g.inv (moveTau F w) (F.𝒟.proj (F.c .exponential (g.μ (moveTau F w))) p) = F.𝒟.proj (GluingProfile.exponential.par (moveTau F w).1) p := by
  have hτ : ContinuousAt (moveTau F) (moveZero F) := (eventually_smoothInto_moveTau F).self_of_nhds.continuousAt
  filter_upwards [g.eq_on_component hF hsp x₁, hτ.eventually (by rw [moveTau_zero]; exact g.inv_apply)] with w a1 a2 h1 h2 p hp
  rw [← a1 h1 h2 p hp]; exact a2.1 _

end MovingGerm

end SFT
