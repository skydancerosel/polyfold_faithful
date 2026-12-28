import SFT.Invariance.PartsVisiblyNear
import SFT.Perturbation.InductionSolutionsVanish
import SFT.Perturbation.InductionStepBasics
import SFT.Perturbation.PiecesNearSolutions
import SFT.Perturbation.InterleaveSteps
import SFT.Perturbation.InductionCollarIso
import SFT.Perturbation.SameShapeImage

/-!
# The limits of the parts of convergent buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

Let `α_k` be buildings with parts `S_k` which have one floor. Different parts may have components in common.

* `exists_vanish_of_sols`: near a solution the perturbations vanish at large depth, for one floor and for several floors.
* **`exists_tendsto_part`**: if solutions `γ_k` converge to a solution `y`, then their parts `S_k` converge to a part of `y`.
* **`exists_partData_of_tendsto`**: if buildings `α_k` converge to `p`, and their parts `S_{k,c}`, which cover `α_k` and contain the marked points of the sphere, converge to buildings `y_c`, then the `y_c` are parts of `p` which cover `p` and contain the marked points of the sphere. The `α_k` need not be solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Solutions -/

section Sols

variable {K : Type} [DataKeys δ K] {R : CRRep δ} {𝒟 : K → ClassData δ} {a : K} {y : Building H 3 (δ.δ 0).δ} {t : ℝ}

/-- A solution has one floor, for a free key, or it is a product of solutions. -/
theorem top_eq_zero_or_mem_prodSols (ha : IsGood R stdRho 𝒟 a) (hy : (buildingClass δ y, t) ∈ (𝒟 a).sols) : (DataKeys.free (δ := δ) a ∧ y.data.top = 0) ∨ (buildingClass δ y, t) ∈ prodSols 𝒟 a := by
  by_cases hf : DataKeys.free (δ := δ) a
  · rcases Nat.eq_zero_or_pos y.data.top with h | h
    · exact .inl ⟨hf, h⟩
    · exact .inr (ha.sols_conn hf ▸ ⟨hy, h⟩)
  · exact .inr (ha.sols_not hf ▸ hy)

/-- A solution has the key `a`. -/
theorem mem_of_mem_sols (ha : IsGood R stdRho 𝒟 a) (hy : (buildingClass δ y, t) ∈ (𝒟 a).sols) : DataKeys.Mem a y := (DataKeys.mem_memSet a y).1 (ha.sub_class (ha.sub hy.1))

/-- The trivial cylinders of a solution are holomorphic. -/
theorem cylHolomorphic_of_mem_sols (ha : IsGood R stdRho 𝒟 a) (hy : (buildingClass δ y, t) ∈ (𝒟 a).sols) : y.CylHolomorphic := by
  rcases top_eq_zero_or_mem_prodSols ha hy with ⟨h1, h2⟩ | h
  · exact fun x hx => absurd hx (DataKeys.not_isTrivialCyl a y (mem_of_mem_sols ha hy) h1 h2 x)
  · exact (mem_prodSols.1 h).2.2.1

/-- **Near a solution the forms `e` with `Λ(e) > 0` vanish at large depth**, at the free punctures and in the necks, and on the trivial cylinders of the solution. -/
theorem exists_vanish_of_sols (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (ha : IsGood R stdRho 𝒟 a) (hy : (buildingClass δ y, t) ∈ (𝒟 a).sols) :
    ∃ (X : ChartData δ) (_ : Building.Iso y (X.glued X.center X.center_mem)) (ℓ₀ : ℝ), X.IsFull ∧ 0 ≤ ℓ₀ ∧ ∀ᶠ r in 𝓝 X.center, ∀ (hr : r ∈ X.O) (e : (X.glued r hr).Forms), 0 < (𝒟 a).Λ (formClass (X.glued r hr) e) →
      VanishesOn (p := ⟨r, hr⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) e.down ∧ VanishesOn (p := ⟨r, hr⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) e.down := by
  rcases top_eq_zero_or_mem_prodSols ha hy with ⟨h1, h2⟩ | h
  · exact exists_vanish_near (hasNeckRep_of_interior ha.multi (ha.sub hy.1) (ha.sub_class (ha.sub hy.1)) h1 h2) fun x hx => ha.multi.2 x (by change R.g x ∈ (𝒟 a).Up; rw [hx]; exact ha.sub hy.1)
  · exact exists_vanish_of_collar hE hU hc h𝒟 h (ha.collar y t h)

/-- **The parts of convergent solutions converge.** Let solutions `γ_k` for the key `a` converge to a solution `y`, and let `S_k` be parts of `γ_k` with one floor. Then the buildings `S_k` converge to a part of `y`. -/
theorem exists_tendsto_part (hn : 2 ≤ n) (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (ha : IsGood R stdRho 𝒟 a)
    {𝒰 : Ultrafilter ℕ} {γ : ℕ → Building H 3 (δ.δ 0).δ} {τ : ℕ → ℝ} (hγ : ∀ᶠ k in (𝒰 : Filter ℕ), (buildingClass δ (γ k), τ k) ∈ (𝒟 a).sols) (hy : (buildingClass δ y, t) ∈ (𝒟 a).sols)
    (hlim : Tendsto (fun k => bldClass (γ k)) 𝒰 (𝓝 (bldClass y))) {S : ∀ k, Set (γ k).dom.S} {m : ℕ → ℕ} (hS : ∀ k, (γ k).data.IsPart (S k) (m k) (m k)) :
    ∃ P : PartData y, Tendsto (fun k => bldClass (Building.part (hS k))) 𝒰 (𝓝 (bldClass P.y)) := by
  obtain ⟨X, Φ, ℓ₀, x1, x2, x3⟩ := exists_vanish_of_sols hE hU hc h𝒟 ha hy
  have hcyl := cylHolomorphic_of_mem_sols ha hy
  obtain ⟨𝒞, -⟩ := exists_partCover Φ y.cls hcyl (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  have := 𝒞.fin
  by_contra hcon
  have h1 : ∀ i, ∃ N : Set (BldSpace δ), IsOpen N ∧ bldClass (𝒞.P i).y ∈ N ∧ ∀ᶠ k in (𝒰 : Filter ℕ), bldClass (Building.part (hS k)) ∉ N := fun i => by
    by_contra h2
    push Not at h2
    exact hcon ⟨𝒞.P i, tendsto_nhds.2 fun N hN hN' => h2 N hN hN'⟩
  choose N n1 n2 n3 using h1
  let 𝒞' : PartCover Φ y.cls := { 𝒞 with
    U := fun i => {r | ∀ hr : r ∈ (𝒞.Xc i).O, buildingClass δ ((𝒞.Xc i).glued r hr) ∈ N i}
    mem_U := fun i => (𝒞.full i).eventually_class_mem (n1 i) (by
      obtain ⟨Φ', -⟩ := (𝒞.Xc i).exists_isoCenter
      rw [← buildingClass_eq.2 ⟨(𝒞.Φc i).trans Φ'.symm⟩]; exact n2 i) }
  obtain ⟨V, v1, v2, v3⟩ := exists_open_member x1 Φ (x3.and (partsNear_of_holOff hn hcyl 𝒞' ℓ₀))
  obtain ⟨k, hk1, hk2, hk3⟩ := ((eventually_all.2 n3).and (hγ.and (hlim.eventually (v1.mem_nhds v2)))).exists
  obtain ⟨x, ⟨h1, h2⟩, hx, ⟨f⟩⟩ := v3 _ hk3
  obtain ⟨-, -, e, he, hs⟩ := ClassData.mem_sols.1 hk2
  obtain ⟨h3, h4⟩ := h1 hx (f.actCLE e) (by rwa [formClass_iso])
  have h5 : ∀ T : Set X.Srf.S, VanishesOn (p := ⟨x, hx⟩) T (f.actCLE e).down → VanishesOn (p := ⟨x, hx⟩) T (X.glued x hx).cr.down := fun T h ζ hζ => by
    have h6 : (X.glued x hx).cr = τ k • f.actCLE e := by rw [← Building.actCLE_cr f, hs, map_smul]
    exact (congrArg (fun e : (X.glued x hx).Forms => e.down.1 ζ) h6).trans ((congrArg (τ k • ·) (h ζ hζ)).trans (smul_zero _))
  have hS' := Building.isPart_image f (hS k)
  obtain ⟨i, -, r, hr, G, hrU, -⟩ := h2 hx (h5 _ h3) (h5 _ h4) _ (m k) hS'
  obtain ⟨g, -⟩ := Building.exists_iso_isPart f (hS k) hS' rfl
  refine hk1 i ?_
  rw [show bldClass (Building.part (hS k)) = buildingClass δ ((𝒞.Xc i).glued r hr) from buildingClass_eq.2 ⟨g.trans G.symm⟩]
  exact hrU hr

end Sols

/-! ## 2. The limits of parts of buildings which need not be solutions -/

/-- **Finitely many points, one on each component**, off a finite set. -/
theorem exists_points_components (X : NodedSurface) {F : Set X.S} (hF : F.Finite) : ∃ T : Set X.S, T.Finite ∧ (∀ s ∈ T, s ∉ F) ∧ ∀ x, ∃ s ∈ T, s ∈ connectedComponent x := by
  have hl : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : Finite (ConnectedComponents X.S) := inferInstance
  have h1 : ∀ c : ConnectedComponents X.S, ∃ s : X.S, (s : ConnectedComponents X.S) = c ∧ s ∉ F := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨s, h1, h2⟩ := exists_notMem_finite hF (isOpen_connectedComponent (x := x)) mem_connectedComponent
    exact ⟨s, ConnectedComponents.coe_eq_coe'.2 h1, h2⟩
  choose s h1 h2 using h1
  exact ⟨range s, finite_range s, by rintro _ ⟨c, rfl⟩; exact h2 c, fun x => ⟨s x, ⟨_, rfl⟩, ConnectedComponents.coe_eq_coe'.1 (h1 x)⟩⟩

/-- The limit of buildings `β_k` which agree with members of `X` for all `k` with `P k`, where `P` holds for almost all `k`. -/
theorem nonempty_iso_of_visible_eventually {X : ChartData δ} {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {β : ℕ → Building H 3 (δ.δ 0).δ} {y : Building H 3 (δ.δ 0).δ} (hy : Tendsto (fun k => bldClass (β k)) 𝒰 (𝓝 (bldClass y)))
    {r : ℕ → X.Sp 0} {ℓ : ℕ → ℝ} (hrl : Tendsto r 𝒰 (𝓝 X.center)) (hℓ : Tendsto ℓ 𝒰 atTop) {P : ℕ → Prop} (hP : ∀ᶠ k in (𝒰 : Filter ℕ), P k)
    (h : ∀ k, P k → ∃ (hr : r k ∈ X.O) (e : (X.glued (r k) hr).dom.Iso (β k).dom), BuildingData.AgreesAlong e (X.glued (r k) hr).data (β k).data (ChartData.hidden (r k) (ℓ k)))
    (hnum : ∀ k, P k → (β k).data.partInv univ = (X.glued X.center X.center_mem).data.partInv univ) (hcls : ∀ k, P k → (β k).cls = y.cls) : Nonempty (Building.Iso y (X.glued X.center X.center_mem)) := by
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_subtype hP
  choose hr e he using fun t : {k // P k} => h t.1 t.2
  exact nonempty_iso_of_visible (k := fun t : {k // P k} => t.1) (r := fun t => r t.1) (ℓ := fun t => ℓ t.1) (α := fun t => β t.1) (h𝒱.mono_right h𝒰) hr (hrl.comp h𝒱) (hℓ.comp h𝒱) e he (fun t => hnum t.1 t.2) (hy.comp h𝒱)
    fun t => (Building.inv_eq_of_cls (hcls t.1 t.2)).symm

/-- **A visible limit in a chart is the limit.** If the buildings `β_k` converge to `y` and agree, for every neighbourhood `U` of the centre and every depth `ℓ`, for almost all `k` with members of `X` with parameters in `U` up to the depth `ℓ`, then `y` is the building at the centre. -/
theorem nonempty_iso_of_eventually_visible {X : ChartData δ} {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {β : ℕ → Building H 3 (δ.δ 0).δ} {y : Building H 3 (δ.δ 0).δ} (hy : Tendsto (fun k => bldClass (β k)) 𝒰 (𝓝 (bldClass y)))
    (h : ∀ U ∈ 𝓝 X.center, ∀ ℓ : ℝ, ∀ᶠ k in (𝒰 : Filter ℕ), ∃ (r : X.Sp 0) (hr : r ∈ X.O) (e : (X.glued r hr).dom.Iso (β k).dom), r ∈ U ∧ BuildingData.AgreesAlong e (X.glued r hr).data (β k).data (ChartData.hidden r ℓ))
    (hnum : ∀ᶠ k in (𝒰 : Filter ℕ), (β k).data.partInv univ = (X.glued X.center X.center_mem).data.partInv univ) : Nonempty (Building.Iso y (X.glued X.center X.center_mem)) := by
  let G : ℕ → X.Sp 0 × ℝ → Prop := fun k w => 0 < w.2 ∧ ∃ (hr : w.1 ∈ X.O) (e : (X.glued w.1 hr).dom.Iso (β k).dom), BuildingData.AgreesAlong e (X.glued w.1 hr).data (β k).data (ChartData.hidden w.1 w.2⁻¹)
  obtain ⟨w, hw, hw'⟩ := exists_tendsto_of_nhds (S := X.Sp 0 × ℝ) (y₀ := (X.center, 0)) (k := fun k => k) (l := (𝒰 : Filter ℕ)) (tendsto_id'.2 h𝒰) (R := G) fun W hW => by
    obtain ⟨U, hU, T, hT, hUT⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
    filter_upwards [h U hU (ε / 2)⁻¹] with k ⟨r, hr, e, h1, h2⟩
    refine ⟨(r, ε / 2), hUT ⟨h1, hεT ?_⟩, half_pos hε, hr, e, h2⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hG : ∀ k, G k (w k) → 0 < (w k).2 := fun k h => h.1
  have hw2 : Tendsto (fun k => (w k).2) 𝒰 (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).comp hw, hw'.mono hG⟩
  exact nonempty_iso_of_visible_eventually h𝒰 hy (r := fun k => (w k).1) (ℓ := fun k => (w k).2⁻¹) ((continuous_fst.tendsto _).comp hw) (tendsto_inv_nhdsGT_zero.comp hw2) (hw'.and (hnum.and (eventually_cls hy))) (fun k h => h.1.2) (fun k h => h.2.1) fun k h => h.2.2

/-- **The limits of parts are parts of the limit.** Let the buildings `α_k` converge to `p`, whose trivial cylinders are holomorphic. For finitely many indices `c` let `S_{k,c}` be parts of `α_k` with one floor which contain the marked points of the sphere and together cover `α_k`, and which converge to buildings `y_c`. Then there are parts `P_c` of `p`, `P_c ≅ y_c`, which contain the marked points of the sphere and cover `p`. -/
theorem exists_partData_of_tendsto {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {p : Building H 3 (δ.δ 0).δ} (hp : p.CylHolomorphic) {α : ℕ → Building H 3 (δ.δ 0).δ} (hα : Tendsto (fun k => bldClass (α k)) 𝒰 (𝓝 (bldClass p)))
    {K : Type} [Finite K] {S : ∀ k, K → Set (α k).dom.S} {m : ℕ → K → ℕ} (hS : ∀ k c, (α k).data.IsPart (S k c) (m k c) (m k c)) (hm : ∀ k c, (α k).data.sphereMark ⊆ S k c) (hcov : ∀ k x, ∃ c, x ∈ S k c)
    {y : K → Building H 3 (δ.δ 0).δ} (hy : ∀ c, Tendsto (fun k => bldClass (Building.part (hS k c))) 𝒰 (𝓝 (bldClass (y c)))) :
    ∃ P : K → PartData p, (∀ c, p.data.sphereMark ⊆ (P c).W) ∧ (∀ c, Nonempty (Building.Iso (y c) (P c).y)) ∧ ∀ x, ∃ c, x ∈ (P c).W := by
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  obtain ⟨𝒞, -⟩ := exists_partCover Φ p.cls hp (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  have := 𝒞.fin
  have hsp : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  obtain ⟨T, hT, hT', hTc⟩ := exists_points_components (NodedSurface.sigma X.Y) hsp
  -- the members for given neighbourhoods and depth
  let G : (K → 𝒞.ι) → (∀ i, Set ((𝒞.Xc i).Sp 0)) → ℝ → ℕ → Prop := fun I U ℓ k => ∃ (x : X.Sp 0) (hx : x ∈ X.O) (f : Building.Iso (α k) (X.glued x hx)), ∀ c,
    p.data.sphereMark ⊆ (𝒞.P (I c)).W ∧ (∀ s ∈ T, X.pr x s ∈ f.φ.φ '' S k c → s ∈ partSet Φ (𝒞.P (I c))) ∧ (Building.part (hS k c)).data.partInv univ = (𝒞.P (I c)).y.data.partInv univ ∧
      ∃ (r : (𝒞.Xc (I c)).Sp 0) (hr : r ∈ (𝒞.Xc (I c)).O) (e : ((𝒞.Xc (I c)).glued r hr).dom.Iso (Building.part (hS k c)).dom), r ∈ U (I c) ∧ BuildingData.AgreesAlong e ((𝒞.Xc (I c)).glued r hr).data (Building.part (hS k c)).data (ChartData.hidden r ℓ)
  have hG : ∀ I U U' ℓ ℓ' k, (∀ i, U i ⊆ U' i) → ℓ' ≤ ℓ → G I U ℓ k → G I U' ℓ' k := fun I U U' ℓ ℓ' k h1 h2 ⟨x, hx, f, h3⟩ =>
    ⟨x, hx, f, fun c => by obtain ⟨a1, a2, a3, r, hr, e, a4, a5⟩ := h3 c; exact ⟨a1, a2, a3, r, hr, e, h1 _ a4, a5.mono (hidden_anti r h2)⟩⟩
  have h1 : ∀ U : ∀ i, Set ((𝒞.Xc i).Sp 0), (∀ i, U i ∈ 𝓝 (𝒞.Xc i).center) → ∀ ℓ, ∀ᶠ k in (𝒰 : Filter ℕ), ∃ I, G I U ℓ k := fun U hU ℓ => by
    let 𝒞' : PartCover Φ p.cls := { 𝒞 with U := U, mem_U := hU }
    obtain ⟨V, v1, v2, v3⟩ := exists_open_member hX Φ (partsVisiblyNear hp 𝒞' ℓ hT hT')
    filter_upwards [hα.eventually (v1.mem_nhds v2)] with k hk
    obtain ⟨x, h2, hx, ⟨f⟩⟩ := v3 _ hk
    have hS' := fun c => Building.isPart_image f (hS k c)
    choose I i1 i2 i3 i4 using fun c => h2 hx _ _ (hS' c)
    refine ⟨I, x, hx, f, fun c => ?_⟩
    obtain ⟨g, -⟩ := Building.exists_iso_isPart f (hS k c) (hS' c) rfl
    obtain ⟨r, hr, e, h3, h4, -⟩ := i3 c
    refine ⟨i1 c (by rw [← f.sphereMark]; exact image_mono (hm k c)), fun s hs h => (i2 c s hs).1 h, (Building.partInv_iso g le_rfl (δ.δ 0).pos isClopen_univ).trans (i4 c), r, hr, e.trans g.symm.φ, h3, ?_⟩
    exact (h4.trans (g.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim)
  obtain ⟨I, hI⟩ : ∃ I, ∀ U : ∀ i, Set ((𝒞.Xc i).Sp 0), (∀ i, U i ∈ 𝓝 (𝒞.Xc i).center) → ∀ ℓ, ∀ᶠ k in (𝒰 : Filter ℕ), G I U ℓ k := by
    by_contra hcon
    push Not at hcon
    choose U hU ℓ hℓ using hcon
    obtain ⟨ℓ₀, hℓ₀⟩ := (finite_range ℓ).bddAbove
    obtain ⟨k, ⟨I, k1⟩, k2⟩ := ((h1 (fun i => ⋂ I', U I' i) (fun i => iInter_mem.2 fun I => hU I i) ℓ₀).and (eventually_all.2 hℓ)).exists
    exact k2 I (hG I (fun i => ⋂ I', U I' i) (U I) ℓ₀ (ℓ I) k (fun i => iInter_subset (fun I' => U I' i) I) (hℓ₀ ⟨I, rfl⟩) k1)
  have h2 := hI (fun _ => univ) (fun _ => univ_mem) 0
  refine ⟨fun c => 𝒞.P (I c), fun c => ?_, fun c => ?_, fun x => ?_⟩
  · obtain ⟨k, x, hx, f, h3⟩ := h2.exists
    exact (h3 c).1
  · obtain ⟨g⟩ := nonempty_iso_of_eventually_visible (X := 𝒞.Xc (I c)) h𝒰 (hy c) (fun U hU ℓ => by
      classical
      refine (hI (update (fun _ => univ) (I c) U) (fun i => ?_) ℓ).mono fun k ⟨x, hx, f, h3⟩ => ?_
      · by_cases hi : i = I c
        · subst hi; rw [update_self]; exact hU
        · rw [update_of_ne hi]; exact univ_mem
      · obtain ⟨-, -, -, r, hr, e, h4, h5⟩ := h3 c
        rw [update_self] at h4
        exact ⟨r, hr, e, h4, h5⟩) (h2.mono fun k ⟨x, hx, f, h3⟩ => (h3 c).2.2.1.trans (congrArg (fun t => t.1) (Building.inv_iso (𝒞.Φc (I c)) le_rfl (δ.δ 0).pos (δ.δ 0).lt)).symm)
    exact ⟨g.trans (𝒞.Φc (I c)).symm⟩
  · obtain ⟨z, rfl⟩ := (readIso Φ).φ.φ.surjective x
    obtain ⟨s, hs, hsz⟩ := hTc z
    obtain ⟨k, x, hx, f, h3⟩ := h2.exists
    obtain ⟨w, hw⟩ := f.φ.φ.surjective (X.pr x s)
    obtain ⟨c, hc⟩ := hcov k w
    have h4 := (h3 c).2.1 s hs ⟨w, hc, hw⟩
    exact ⟨c, ((isRange_partSet Φ (𝒞.P (I c))).clopen).connectedComponent_subset h4 (connectedComponent_eq hsz ▸ mem_connectedComponent)⟩

end SFT
