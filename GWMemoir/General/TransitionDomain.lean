import GWMemoir.General.TransitionPoints
import GWMemoir.General.UniversalFamilies

/-!
# The domains of a transition germ

Memoir, Lemmas 3.14 and 3.16.  Let `D`, `D'` be good data at `α`, `α'` and `Φ₀ : α_{q₀} → α'_{q₀'}` an
isomorphism.  For `q = (a, v, η)` near `q₀` one marks the glued domain `(S_a, j(a, v))` by the points of `M` and by the
points `y(q)` in which the map of `α_q` meets the slices of `D'`.  By the universal property of the good
uniformizing family of `D'` (Theorem 2.19) the marked surface is isomorphic to a member `(a', v')(q)` of this family, by an
isomorphism `Φ_q` with `Φ_{q₀} = Φ₀`; `(a', v')` and `Φ` depend smoothly on `θ(q) = (a, v, y(q))`.

## Main results

* **`exists_markedGerm`**: the germ of Theorem 2.19 along a finite-dimensional family, with the values at
  the single marked points;
* `DomainTransition`: the data `θ`, `(a', v')`, `Φ`;
* **`GoodData.exists_domainTransition`**: they exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. The universal property with distinguished marked points -/

section Germ

variable {κ : GluingProfile} {α : MarkedSurface Unit} {F : LocalFamily α} {X' : NodalSurface 0}
  {𝒟' : SmallDiskStructure X'} {I : Type} [Finite I] {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]

/-- Marked points of the centre and points off the discs are determined by their classes. -/
lemma eq_of_proj_mark {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {p q : X.S}
    (hp : p ∈ 𝒟.dom c) (hq : q ∈ 𝒟.dom c) (hn : q ∉ 𝒟.union) (h : 𝒟.proj c p = 𝒟.proj c q) : p = q := by
  rcases (GluingRel.proj_eq_iff (G := 𝒟.plumb c) hp hq).1 h with h1 | ⟨x, h1⟩
  · exact h1
  · exact absurd (SmallDiskStructure.mem_union.2 ⟨_, SmallDiskStructure.disk_subset_cdisk _ _ h1.2.2.1⟩) hn

/-- **The germ of Theorem 2.19 along a finite-dimensional family** `τ(w) = (b, k, σ)(w)`.  If the isomorphism `ψ`
of the member at `w₀` maps the point `σ_i` to the marked point `P'_i`, so do the isomorphisms `f_w`. -/
theorem exists_markedGerm (hu : UniversalProperty κ F) {τ : B → DomainPar 𝒟' I} {w₀ : B}
    (hτ : ∀ᶠ w in 𝓝 w₀, SmoothInto τ w) {t₀ : DomainPar 𝒟' I} (ht : τ w₀ = t₀) (hg : GoodPoints κ t₀) {P' : I → α.X.S}
    (hP' : range P' = α.marks) {o₀ : F.O}
    (ψ : (𝒟'.glueC (κ.par t₀.1) t₀.2.1.1 t₀.2.1.2).Iso (F.surf κ o₀).X)
    (hψ : ∀ i, ψ.φ (𝒟'.proj (κ.par t₀.1) (t₀.2.2 i)) = F.𝒟.proj (F.c κ o₀) (P' i)) :
    ∃ (μ : B → F.O) (f : ∀ w, 𝒟'.Glued (κ.par (τ w).1) → F.𝒟.Glued (F.c κ (μ w))), μ w₀ = o₀ ∧
      (∀ p, ∀ q ∈ F.𝒟.dom (F.c κ o₀), ψ.φ (𝒟'.proj (κ.par t₀.1) p) = F.𝒟.proj (F.c κ o₀) q →
        f w₀ (𝒟'.proj (κ.par (τ w₀).1) p) = F.𝒟.proj (F.c κ (μ w₀)) q) ∧
      ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => (μ w).1) w ∧
        CoreSmoothAt 𝒟' F.𝒟 id (fun w => κ.par (τ w).1) (fun w => F.c κ (μ w)) f w ∧
        (∃ φ : (𝒟'.glueC (κ.par (τ w).1) (τ w).2.1.1 (τ w).2.1.2).Iso (F.surf κ (μ w)).X, ∀ ζ, φ.φ ζ = f w ζ) ∧
        ∀ i, (τ w).2.2 i ∈ 𝒟'.dom (κ.par (τ w).1) ∧
          f w (𝒟'.proj (κ.par (τ w).1) ((τ w).2.2 i)) = F.𝒟.proj (F.c κ (μ w)) (P' i) := by
  subst ht
  have hmk : ∀ i, P' i ∈ α.marks := fun i => hP' ▸ mem_range_self i
  have hoff : ∀ i, P' i ∉ F.𝒟.union := fun i h => disjoint_left.1 F.off_marks h (hmk i)
  have hdom : ∀ o i, P' i ∈ F.𝒟.dom (F.c κ o) := fun o i => F.marks_dom κ o (hmk i)
  have hPα : α.P () = range P' := by
    rw [hP']; exact (ciSup_unique (s := α.P)).symm
  let ψ' : MarkedSurface.Iso (domSurf κ (fun _ : I => ()) (τ w₀)) (F.surf κ o₀) := ⟨ψ, fun l => by
    change ψ.φ '' (𝒟'.proj (κ.par (τ w₀).1) '' ((τ w₀).2.2 '' {i | () = l})) = F.𝒟.proj (F.c κ o₀) '' α.P l
    have : {i : I | () = l} = univ := eq_univ_of_forall fun i => rfl
    rw [this, image_univ, ← range_comp, ← range_comp, hPα, ← range_comp]
    exact congrArg range (funext hψ)⟩
  obtain ⟨μ, f, h1, h2, h3⟩ := hu X' 𝒟' I (fun _ => ()) (τ w₀) hg o₀ ψ'
  have hc := hτ.self_of_nhds.continuousAt
  have h4 : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (fun w => (μ (τ w)).1) w ∧
        CoreSmoothAt 𝒟' F.𝒟 id (fun w => κ.par (τ w).1) (fun w => F.c κ (μ (τ w))) (fun w => f (τ w)) w := by
    filter_upwards [hc.eventually h3, hτ] with w a1 a2 using a1.smooth B τ w rfl a2
  refine ⟨fun w => μ (τ w), fun w => f (τ w), h1, fun p => h2 _, ?_⟩
  have h5 : ∀ i, ∀ᶠ w in 𝓝 w₀, (τ w).2.2 i ∈ 𝒟'.dom (κ.par (τ w).1) ∧
      f (τ w) (𝒟'.proj (κ.par (τ w).1) ((τ w).2.2 i)) = F.𝒟.proj (F.c κ (μ (τ w))) (P' i) := by
    intro i
    set p₀ := (τ w₀).2.2 i with hp₀
    have b0 : f (τ w₀) (𝒟'.proj (κ.par (τ w₀).1) p₀) = F.𝒟.proj (F.c κ (μ (τ w₀))) (P' i) :=
      h2 _ _ (hdom _ i) (hψ i)
    obtain ⟨G, g1, g2, g3⟩ := h4.self_of_nhds.2 p₀ (hg.mem_dom i) (hg.not_nodal i)
    have g0 := g3.self_of_nhds
    have b1 : G (w₀, p₀) = P' i := eq_of_proj_mark g0.1 (hdom _ i) (hoff i) (g0.2.trans b0)
    have hfin : (range P').Finite := finite_range P'
    have hV : F.𝒟.unionᶜ ∩ (range P' \ {P' i})ᶜ ∈ 𝓝 (P' i) :=
      Filter.inter_mem (SmallDiskStructure.isClosed_union.isOpen_compl.mem_nhds (hoff i))
        ((hfin.sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl)
    have c1 : ContinuousAt (fun w => (w, (τ w).2.2 i)) w₀ :=
      continuousAt_id.prodMk (hτ.self_of_nhds.points i).continuousAt
    have c2 : ContinuousAt (fun w => G (w, (τ w).2.2 i)) w₀ :=
      ContinuousAt.comp (g := G) (f := fun w => (w, (τ w).2.2 i)) g1.continuousAt c1
    have c3 : ∀ᶠ w in 𝓝 w₀, (τ w).2.2 i ∈ 𝒟'.dom (κ.par (τ w).1) := by
      have d1 : ContinuousAt (fun w => (κ.par (τ w).1, (τ w).2.2 i)) w₀ :=
        (ContinuousAt.comp (g := κ.par (X := X')) κ.continuous_par.continuousAt
          (continuousAt_fst.comp hc)).prodMk (hτ.self_of_nhds.points i).continuousAt
      exact d1.eventually (SmallDiskStructure.eventually_mem_dom (hg.mem_dom i) (hg.not_nodal i))
    filter_upwards [c1.eventually g3, c2.preimage_mem_nhds (b1.symm ▸ hV), hc.eventually h3, c3]
      with w a1 a2 a3 a4
    refine ⟨a4, ?_⟩
    obtain ⟨φ, hφ⟩ := a3.iso
    have a5 : f (τ w) (𝒟'.proj (κ.par (τ w).1) ((τ w).2.2 i)) ∈ F.𝒟.proj (F.c κ (μ (τ w))) '' α.P () := by
      have hφ' : φ.φ (𝒟'.proj (κ.par (τ w).1) ((τ w).2.2 i)) =
        f (τ w) (𝒟'.proj (κ.par (τ w).1) ((τ w).2.2 i)) := hφ _
      rw [← hφ']
      refine (φ.2 ()).subset (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ rfl)))
    rw [hPα] at a5
    obtain ⟨-, ⟨j, rfl⟩, a6⟩ := a5
    have a7 : G (w, (τ w).2.2 i) = P' j := eq_of_proj_mark a1.1 (hdom _ j) (hoff j) (a1.2.trans a6.symm)
    have a8 : P' j = P' i := by
      by_contra hne
      exact a2.2 ⟨⟨j, a7.symm⟩, fun h => hne (a7.symm.trans (h.trans b1))⟩
    rw [← a6, a8]
  filter_upwards [h4, hc.eventually h3, eventually_all.2 h5] with w a1 a2 a3
  obtain ⟨φ, hφ⟩ := a2.iso
  exact ⟨a1.1, a1.2, ⟨φ.1, hφ⟩, a3⟩

end Germ

/-! ## 2. The data of a transition germ on the domains -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

/-- The points of `M' ∪ Σ'`, indexed by `{1, …, m} ⊔ Σ'`. -/
def GoodData.specialPt (D' : GoodData α') : Fin m ⊕ D'.stabSet → α'.dom.S :=
  Sum.elim α'.dom.marked Subtype.val

/-- **The data of Lemmas 3.14–3.16** for an isomorphism `Φ₀ : α_{q₀} → α'_{q₀'}`: the finite-dimensional
coordinates `θ(q) = (a, v, y(q))`, defined near `q₀`, and the family `w ↦ (μ(w), f_w)`, `μ(w) = (a', v')(w)`, of
isomorphisms from `(S_a, j(a, v), M ∪ y)` to the surfaces of the family of `D'`. -/
structure DomainTransition {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
    {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
    (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents α'.dom)
    {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
    (Φ₀ : StableMap.Iso (GoodData.fam hT q₀) (GoodData.fam hT' q₀')) where
  B : Type
  [normed : NormedAddCommGroup B]
  [space : NormedSpace ℝ B]
  [finite : FiniteDimensional ℝ B]
  /-- the neighbourhood of `q₀` in the sc-Banach space of all `(a, v, η)` -/
  N : Set (D.ParSp 0)
  isOpen_N : IsOpen N
  mem_N : q₀.1 ∈ N
  N_sub : N ⊆ D.parOpen
  /-- the coordinates `θ(q) = (a, v, y(q))` -/
  θ : D.ParSp 0 → B
  smooth_θ : IsScSmooth (F := ScBanach.const B) N θ
  W : Set B
  isOpen_W : IsOpen W
  mapsTo_θ : MapsTo θ N W
  /-- the gluing parameter, the complex structure and the marked points of `w ∈ B` -/
  τ : B → DomainPar D.family.𝒟 (Fin m ⊕ D'.stabSet)
  smooth_τ : ∀ w ∈ W, SmoothInto τ w
  aL : B →L[ℝ] (α.dom.nodes → ℂ)
  gl_τ : ∀ w ∈ W, (τ w).1.1 = aL w
  par_θ : ∀ p ∈ N, (τ (θ p)).1.1 = p.1
  str_θ : ∀ p ∈ N, (τ (θ p)).2.1.1 = D.family.𝔡.j p.2.1
  mark_τ : ∀ w k, (τ w).2.2 (Sum.inl k) = α.dom.marked k
  /-- the points `y(q)` are the intersections with the slices of `D'` -/
  slice_θ : ∀ p ∈ N, ∀ z : D'.stabSet,
    D.liftMap β p ((τ (θ p)).2.2 (Sum.inr z)) ∈ D'.T.slice (α'.u z)
  M : D'.stabSet → Set α.dom.S
  isOpen_M : ∀ z, IsOpen (M z)
  mem_M : ∀ p ∈ N, ∀ z, (τ (θ p)).2.2 (Sum.inr z) ∈ M z
  unique_M : ∀ p ∈ N, ∀ z, ∀ y ∈ M z, D.liftMap β p y ∈ D'.T.slice (α'.u z) → y = (τ (θ p)).2.2 (Sum.inr z)
  /-- the parameters `(a', v')` -/
  μ : B → D'.family.O
  smooth_μ : ∀ w ∈ W, ContDiffAt ℝ ∞ (fun w => (μ w).1) w
  /-- the isomorphisms -/
  f : ∀ w, D.family.𝒟.Glued (GluingProfile.exponential.par (τ w).1) →
    D'.family.𝒟.Glued (D'.family.c .exponential (μ w))
  core : ∀ w ∈ W, CoreSmoothAt D.family.𝒟 D'.family.𝒟 id (fun w => GluingProfile.exponential.par (τ w).1)
    (fun w => D'.family.c .exponential (μ w)) f w
  iso : ∀ w ∈ W, ∃ φ : (D.family.𝒟.glueC (GluingProfile.exponential.par (τ w).1) (τ w).2.1.1 (τ w).2.1.2).Iso
    (D'.family.surf .exponential (μ w)).X, ∀ ζ, φ.φ ζ = f w ζ
  /-- they respect the marked points -/
  dom_τ : ∀ w ∈ W, ∀ i, (τ w).2.2 i ∈ D.family.𝒟.dom (GluingProfile.exponential.par (τ w).1)
  mark : ∀ w ∈ W, ∀ i, f w (D.family.𝒟.proj (GluingProfile.exponential.par (τ w).1) ((τ w).2.2 i)) =
    D'.family.𝒟.proj (D'.family.c .exponential (μ w)) (D'.specialPt i)
  /-- the value at `q₀` -/
  μ_zero : μ (θ q₀.1) = GoodData.base q₀'
  f_zero : ∀ p ∈ D.𝒟.dom (GoodData.gl q₀).toPlumbing, ∀ p' ∈ D'.𝒟.dom (GoodData.gl q₀').toPlumbing,
    Φ₀.φ.φ (GoodData.pr hT q₀ p) = GoodData.pr hT' q₀' p' →
      f (θ q₀.1) (D.family.𝒟.proj (GluingProfile.exponential.par (τ (θ q₀.1)).1) p) =
        D'.family.𝒟.proj (D'.family.c .exponential (μ (θ q₀.1))) p'

attribute [instance] DomainTransition.normed DomainTransition.space DomainTransition.finite

/-! ## 3. Their existence -/

/-- A linear map of finite-dimensional spaces as an sc-operator. -/
private def constOp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ V'] (T : V →L[ℝ] V') : ScOperator (ScBanach.const V) (ScBanach.const V') where
  lvl _ := T
  incl_comm _ _ := rfl

/-- Composition with a linear map of finite-dimensional spaces. -/
lemma isScSmooth_clm_comp {X : ScBanach} {N : Set (X 0)} (hN : IsScDomain X N) {V V' : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [CompleteSpace V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (T : V →L[ℝ] V') {g : X 0 → V} (hg : IsScSmooth (F := ScBanach.const V) N g) :
    IsScSmooth (F := ScBanach.const V') N fun x => T (g x) :=
  IsScSmooth.comp hN (isScDomain_univ _) ((constOp T).isScSmooth (isScDomain_univ _)) hg
    (mapsTo_univ _ _)

namespace GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
  {hβ : IsCutoff β} {hβ' : IsCutoff β'} (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hT' : SmallDiskStructure.TorusConstituents α'.dom) {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}

lemma specialPt_injective : Injective D'.specialPt := by
  refine Injective.sumElim α'.dom.marked.injective Subtype.val_injective fun k z h => ?_
  exact D'.stab.toIsPartialStabilization.notMem_special z.2 (h ▸ Or.inl (mem_range_self k))

lemma range_specialPt : range D'.specialPt = (stabSurface α' D'.stabSet).marks := by
  rw [marks_stabSurface, specialPt, Set.Sum.elim_range, Subtype.range_val]

/-- **Memoir Lemmas 3.14–3.16**: the data exist, by the universal property of the family of `D'`. -/
theorem exists_domainTransition [T2Space Q] (hu : UniversalProperty .exponential D'.family)
    (Φ₀ : StableMap.Iso (fam hT q₀) (fam hT' q₀')) : Nonempty (DomainTransition hT hT' Φ₀) := by
  classical
  have hfin : Fintype D'.stabSet := D'.stab.finite.fintype
  -- the points `y₀(z)` and the points `y(q)`
  have hoff : ∀ i, D'.specialPt i ∉ D'.family.𝒟.union := fun i h =>
    disjoint_left.1 D'.family.off_marks h (range_specialPt (D' := D') ▸ mem_range_self i)
  have hzd : ∀ z : D'.stabSet, z.1 ∈ D'.𝒟.dom (gl q₀').toPlumbing := fun z =>
    mem_dom_of_notMem_union (D := D') q₀' (hoff (Sum.inr z))
  have hzn : ∀ z : D'.stabSet, z.1 ∉ nodalPts α'.dom := fun z h =>
    D'.stab.toIsPartialStabilization.notMem_special z.2 (Or.inr h)
  choose y₀ hy₀d hy₀n hy₀ using fun z : D'.stabSet => exists_preimage hT hT' Φ₀ (hzd z) (hzn z)
  choose N₁ M ζ hN₁ hqN₁ hN₁s hM hyM hMu hζs hζ0 hζ using fun z : D'.stabSet =>
    exists_slicePoint hT hT' Φ₀ z.2 (hy₀d z) (hy₀n z) (hy₀ z) (W := univ) univ_mem
  -- the coordinates
  let B : Type := (α.dom.nodes → ℂ) × D.family.𝔡.E × (D'.stabSet → ℂ)
  let θ : D.ParSp 0 → B := fun p => (p.1, p.2.1, fun z => ζ z p)
  let N₀ : Set (D.ParSp 0) := (⋂ z, N₁ z) ∩ D.parOpen
  have hN₀ : IsOpen N₀ := (isOpen_iInter_of_finite hN₁).inter D.isOpen_parOpen
  have hqN₀ : q₀.1 ∈ N₀ := ⟨mem_iInter.2 hqN₁, params_subset q₀⟩
  have hdom := isScDomain_open hN₀
  have hθ : IsScSmooth (F := ScBanach.const B) N₀ θ := by
    have h1 := isScSmooth_clm_comp hdom (ContinuousLinearMap.inl ℝ (α.dom.nodes → ℂ)
      (D.family.𝔡.E × (D'.stabSet → ℂ))) (isScSmooth_gluing.of_subset hdom inter_subset_right)
    have h2 := isScSmooth_clm_comp hdom ((ContinuousLinearMap.inr ℝ (α.dom.nodes → ℂ)
      (D.family.𝔡.E × (D'.stabSet → ℂ))).comp (ContinuousLinearMap.inl ℝ D.family.𝔡.E (D'.stabSet → ℂ)))
      (isScSmooth_def.of_subset hdom inter_subset_right)
    have h3 := fun z : D'.stabSet => isScSmooth_clm_comp hdom ((ContinuousLinearMap.inr ℝ (α.dom.nodes → ℂ)
      (D.family.𝔡.E × (D'.stabSet → ℂ))).comp ((ContinuousLinearMap.inr ℝ D.family.𝔡.E
        (D'.stabSet → ℂ)).comp (ContinuousLinearMap.single ℝ (fun _ : D'.stabSet => ℂ) z)))
      ((hζs z).of_subset hdom (inter_subset_left.trans (iInter_subset _ z)))
    refine ((h1.add hdom h2).add hdom (IsScSmooth.finsetSum hdom Finset.univ fun z _ => h3 z)).congr hdom
      fun p _ => ?_
    have e : ∑ z : D'.stabSet, ((ContinuousLinearMap.inr ℝ (α.dom.nodes → ℂ)
      (D.family.𝔡.E × (D'.stabSet → ℂ))).comp ((ContinuousLinearMap.inr ℝ D.family.𝔡.E
        (D'.stabSet → ℂ)).comp (ContinuousLinearMap.single ℝ (fun _ : D'.stabSet => ℂ) z))) (ζ z p) =
        ((0, 0, fun z => ζ z p) : B) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← map_sum, ← map_sum]
      have : ∑ z, (ContinuousLinearMap.single ℝ (fun _ : D'.stabSet => ℂ) z) (ζ z p) = fun z => ζ z p :=
        Finset.univ_sum_single fun z => ζ z p
      rw [this]; rfl
    refine (congrArg (fun b : B => ((p.1, 0) + (0, p.2.1, 0) : B) + b) e).trans ?_
    change _ = ((p.1, p.2.1, fun z => ζ z p) : B)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (add_zero _).trans (add_zero _)
    · exact (add_zero _).trans (zero_add _)
    · exact (congrArg (· + _) (zero_add _)).trans (zero_add _)
  have hθc : ContinuousOn θ N₀ := continuousOn_of_isScSmooth hθ
  have hO : IsOpen {w : B | (w.1, w.2.1) ∈ D.family.O} :=
    D.family.isOpen_O.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  let τ : B → DomainPar D.family.𝒟 (Fin m ⊕ D'.stabSet) := fun w =>
    (if h : ((w.1, w.2.1) : D.family.Param) ∈ D.family.O then
        (D.family.a ⟨_, h⟩, ⟨D.family.𝔡.j w.2.1, D.family.agreesOn ⟨_, h⟩⟩)
      else (D.family.a (base q₀), ⟨str q₀, agreesOn_str q₀⟩) :
      GluingPar (stabSurface α D.stabSet).X × {k // D.family.𝒟.AgreesOn k}) |> fun b =>
      (b.1, b.2, Sum.elim α.dom.marked fun z => ofPlane (A := E2) (y₀ z) (w.2.2 z))
  have hτ : ∀ w : B, ∀ h : ((w.1, w.2.1) : D.family.Param) ∈ D.family.O, τ w =
      (D.family.a ⟨_, h⟩, ⟨D.family.𝔡.j w.2.1, D.family.agreesOn ⟨_, h⟩⟩,
        Sum.elim α.dom.marked fun z => ofPlane (A := E2) (y₀ z) (w.2.2 z)) := fun w h => by
    simp only [τ, dif_pos h]; rfl
  have hw₀ : ((θ q₀.1).1, (θ q₀.1).2.1) = D.surfPar q₀.1 := rfl
  have hτs : ∀ᶠ w in 𝓝 (θ q₀.1), SmoothInto τ w := by
    have h1 : ∀ᶠ w : B in 𝓝 (θ q₀.1), ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (ofPlane (A := E2) (y₀ z)) (w.2.2 z) := by
      refine eventually_all.2 fun z => ?_
      have h2 : Tendsto (fun w : B => w.2.2 z) (𝓝 (θ q₀.1)) (𝓝 (toPlane (A := E2) (y₀ z) (y₀ z))) := by
        have h3 : Continuous fun w : B => w.2.2 z :=
          (continuous_apply z).comp (continuous_snd.comp continuous_snd)
        have h4 := h3.tendsto (θ q₀.1)
        rwa [show (θ q₀.1).2.2 z = toPlane (A := E2) (y₀ z) (y₀ z) from hζ0 z] at h4
      exact h2.eventually (contMDiffAt_ofPlane (A := E2) (y₀ z))
    filter_upwards [hO.mem_nhds (show θ q₀.1 ∈ _ from par_mem q₀), h1] with w hw h2
    have hev : ∀ᶠ w' in 𝓝 w, (w'.1, w'.2.1) ∈ D.family.O := hO.mem_nhds hw
    refine ⟨?_, ?_, fun i => ?_⟩
    · refine (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := w)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with w' hw'
      rw [hτ w' hw']; rfl
    · have h3 : SmoothFamilyAt (fun w : B => (D.family.𝔡.j w.2.1).J) w :=
        SmoothFamilyAt.comp (τ := fun w : B => w.2.1) (D.family.smoothJ ⟨_, hw⟩)
          (contDiffAt_fst.comp w contDiffAt_snd)
      intro x₀
      refine (h3 x₀).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually hev] with z hz
      have e : (τ z.1).2.1.1 = D.family.𝔡.j z.1.2.1 := by rw [hτ z.1 hz]
      simp only [e]
    · cases i with
      | inl k => exact contMDiffAt_const
      | inr z =>
        exact ContMDiffAt.comp (g := ofPlane (A := E2) (y₀ z)) (f := fun w : B => w.2.2 z) w (h2 z)
          (((contDiff_apply ℝ ℂ z).comp (contDiff_snd.comp contDiff_snd)).contMDiff.contMDiffAt)
  -- the member at `q₀`
  let t₀ : DomainPar D.family.𝒟 (Fin m ⊕ D'.stabSet) :=
    (D.family.a (base q₀), ⟨str q₀, agreesOn_str q₀⟩, Sum.elim α.dom.marked y₀)
  have ht : τ (θ q₀.1) = t₀ := by
    rw [hτ _ (par_mem q₀)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    cases i with
    | inl k => rfl
    | inr z =>
      change ofPlane (A := E2) (y₀ z) (ζ z q₀.1) = y₀ z
      rw [hζ0, ofPlane_toPlane_self]
  have hmk : ∀ i, Φ₀.φ.φ (pr hT q₀ (t₀.2.2 i)) = pr hT' q₀' (D'.specialPt i) := by
    intro i
    cases i with
    | inl k => exact Φ₀.φ.marked k
    | inr z => exact hy₀ z
  have hdom' : ∀ i, D'.specialPt i ∈ D'.𝒟.dom (gl q₀').toPlumbing := fun i =>
    mem_dom_of_notMem_union (D := D') q₀' (hoff i)
  have hg : GoodPoints .exponential t₀ := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · cases i with
      | inl k =>
        refine mem_dom_of_notMem_union (D := D) q₀ fun h => disjoint_left.1 D.family.off_marks h ?_
        rw [marks_stabSurface]; exact Or.inl (mem_range_self k)
      | inr z => exact hy₀d z
    · cases i with
      | inl k => rintro ⟨e, he, h⟩; exact α.dom.marked_not_nodal k e he h
      | inr z => exact hy₀n z
    · refine specialPt_injective (D' := D') (eq_of_proj_mark (𝒟 := D'.family.𝒟) (c := (gl q₀').toPlumbing)
        (hdom' i) (hdom' j) (hoff j) ?_)
      exact (hmk i).symm.trans ((congrArg Φ₀.φ.φ hij).trans (hmk j))
  let ψ : (D.family.𝒟.glueC (GluingProfile.exponential.par t₀.1) t₀.2.1.1 t₀.2.1.2).Iso
      (D'.family.surf .exponential (base q₀')).X := ⟨Φ₀.φ.φ, Φ₀.φ.holo, fun i => i.elim0, Φ₀.φ.nodes⟩
  obtain ⟨μ, f, h1, h2, h3⟩ := exists_markedGerm hu hτs ht hg (range_specialPt (D' := D')) ψ hmk
  obtain ⟨W, hWs, hW, hwW⟩ := _root_.mem_nhds_iff.1 ((h3.and hτs).and (hO.mem_nhds (par_mem q₀)))
  refine ⟨{
    B := B
    N := N₀ ∩ θ ⁻¹' W
    isOpen_N := hθc.isOpen_inter_preimage hN₀ hW
    mem_N := ⟨hqN₀, hwW⟩
    N_sub := fun p hp => hp.1.2
    θ := θ
    smooth_θ := hθ.of_subset (isScDomain_open (hθc.isOpen_inter_preimage hN₀ hW)) inter_subset_left
    W := W
    isOpen_W := hW
    mapsTo_θ := fun p hp => hp.2
    τ := τ
    smooth_τ := fun w hw => (hWs hw).1.2
    aL := ContinuousLinearMap.fst ℝ _ _
    gl_τ := fun w hw => by rw [hτ w (hWs hw).2]; rfl
    par_θ := fun p hp => by rw [hτ (θ p) (hWs hp.2).2]; rfl
    str_θ := fun p hp => by rw [hτ (θ p) (hWs hp.2).2]
    mark_τ := fun w k => rfl
    slice_θ := fun p hp z => (hζ z p (mem_iInter.1 hp.1.1 z)).2.1
    M := M
    isOpen_M := hM
    mem_M := fun p hp z => (hζ z p (mem_iInter.1 hp.1.1 z)).1
    unique_M := fun p hp z => (hζ z p (mem_iInter.1 hp.1.1 z)).2.2
    μ := μ
    smooth_μ := fun w hw => (hWs hw).1.1.1
    f := f
    core := fun w hw => (hWs hw).1.1.2.1
    iso := fun w hw => (hWs hw).1.1.2.2.1
    dom_τ := fun w hw i => ((hWs hw).1.1.2.2.2 i).1
    mark := fun w hw i => ((hWs hw).1.1.2.2.2 i).2
    μ_zero := h1
    f_zero := fun p _ p' hp' h => h2 p p' hp' h }⟩

end GoodData

end GWMemoir.General
