import SFT.Building.AreaGlue
import SFT.Building.CylinderCriterion

/-!
# Trivial cylinders glued from trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 3.1 and Definition 8.4: the interfaces of a building of trivial cylinders are
glued, with maps close to the given ones.

* `BuildingData.exists_trivialization`: the homotopies of the trivial cylinders of a building, as one homotopy which accumulates at the punctures on the
  periodic orbits only; `BuildingData.exists_nearTrivialization`: the same for all maps near the given one.
* `MultiDisks.exists_glued_homotopy`: a homotopy on `S` which stays in an open set `W` on the discs gives one on the glued surface, constant near the punctures.
* `BuildingData.IsBuilding.exists_ends`: if all constituents of a glued component are trivial cylinders, there are a positive and a negative puncture
  on it, with the same orbit: the ones on the highest and on the lowest constituent.
* `MultiDisks.neck_mem`: the necks of such a component are mapped to the neighbourhood of the orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. The trivial cylinders of a building -/

theorem range_eq_of_reps {P : PeriodicOrbit E Q} {γ γ' : EmbeddedLoop E Q} (h : γ ∈ P.reps) (h' : γ' ∈ P.reps) : range γ'.1 = range γ.1 := by
  obtain ⟨c, hc⟩ := (P.mem_reps_iff h).1 h'
  rw [show γ'.1 = γ.1 ∘ fun t => t + c from funext hc]
  exact (add_right_surjective c).range_comp _

namespace BuildingData

section One

variable {X : NodedSurface} {B : BuildingData H X}

theorem IsTrivialCyl.of_mem {x y : X.S} (h : B.IsTrivialCyl x) (hy : y ∈ connectedComponent x) : B.IsTrivialCyl y := by
  unfold IsTrivialCyl at h ⊢
  rwa [← connectedComponent_eq hy]

/-- The union of the trivial cylinders is open and closed. -/
theorem isClopen_trivialCyl : IsClopen {y | B.IsTrivialCyl y} := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
  · filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with w hw h
    exact hy (h.of_mem (connectedComponent_eq hw ▸ mem_connectedComponent))
  · filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with w hw using IsTrivialCyl.of_mem hy hw

/-- `Γ` contains a parametrization of the orbit of each puncture. -/
def HasLoops (B : BuildingData H X) (Γ : Set (EmbeddedLoop E Q)) : Prop :=
  ∀ z ∈ B.punct, ∀ P, B.orbit z = some P → ∃ γ ∈ Γ, γ ∈ P.1.reps

theorem HasLoops.range_subset {Γ : Set (EmbeddedLoop E Q)} (h : B.HasLoops Γ) {z : X.S} (hz : z ∈ B.punct) {P : orbits H}
    (hP : B.orbit z = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) : range γ.1 ⊆ loopSet Γ ∅ := by
  obtain ⟨γ', h1, h2⟩ := h z hz P hP
  rw [range_eq_of_reps h2 hγ]
  exact fun q hq => mem_loopSet_empty.2 ⟨γ', h1, hq⟩

/-- Finitely many loops as in `HasLoops`. -/
theorem IsBuilding.exists_loops {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ) :
    ∃ Γ : Set (EmbeddedLoop E Q), Γ.Finite ∧ (∀ γ ∈ Γ, IsReebLoop H γ) ∧ B.HasLoops Γ := by
  have hf : Finite B.punct := hB.finite_punct
  choose P hP using fun z : B.punct => hB.exists_orbit z.2
  choose γ hγ using fun z : B.punct => (P z).1.reps_nonempty
  refine ⟨range γ, finite_range _, by rintro _ ⟨z, rfl⟩; exact (P z).2.isReebLoop (hγ z), fun z hz R hR => ⟨γ ⟨z, hz⟩, ⟨_, rfl⟩, ?_⟩⟩
  have h1 : R = P ⟨z, hz⟩ := Option.some.inj (hR.symm.trans (hP ⟨z, hz⟩))
  rw [h1]; exact hγ _

/-- **The homotopies of all trivial cylinders** of a building. -/
theorem exists_trivialization {Γ : Set (EmbeddedLoop E Q)} (hΓ : B.HasLoops Γ) :
    ∃ f : ℝ → X.S → Q, ContinuousOn (uncurry f) (Icc 0 1 ×ˢ ({y | B.IsTrivialCyl y} \ B.punct)) ∧
      (∀ y, B.IsTrivialCyl y → y ∉ B.punct → f 0 y = B.u y) ∧ (∀ y, B.IsTrivialCyl y → y ∉ B.punct → f 1 y ∈ loopSet Γ ∅) ∧
      ∀ z ∈ B.punct, B.IsTrivialCyl z → ∀ U, IsOpen U → loopSet Γ ∅ ⊆ U → ∀ᶠ w in 𝓝[≠] z, ∀ t ∈ Icc (0 : ℝ) 1, f t w ∈ U := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨c, hc, hc'⟩ : ∃ c : X.S → X.S, (∀ y, y ∈ connectedComponent (c y)) ∧ ∀ y w, w ∈ connectedComponent y → c w = c y := by
    let σ : ConnectedComponents X.S → X.S := surjInv ConnectedComponents.surjective_coe
    have hσ : ∀ C, (σ C : ConnectedComponents X.S) = C := surjInv_eq ConnectedComponents.surjective_coe
    exact ⟨fun y => σ y, fun y => ConnectedComponents.coe_eq_coe'.1 (hσ y).symm, fun y w h => congrArg σ (ConnectedComponents.coe_eq_coe'.2 h)⟩
  have key : ∀ x, B.IsTrivialCyl x → ∃ f : unitInterval → X.S → Q, ContinuousOn (uncurry f) (univ ×ˢ (connectedComponent x \ B.punct)) ∧
      (∀ y ∈ B.punct ∩ connectedComponent x, ∀ U, IsOpen U → loopSet Γ ∅ ⊆ U → ∀ᶠ w in 𝓝[≠] y, ∀ t, f t w ∈ U) ∧
      (∀ y ∈ connectedComponent x \ B.punct, f 0 y = B.u y) ∧ ∀ y ∈ connectedComponent x \ B.punct, f 1 y ∈ loopSet Γ ∅ := fun x hx => by
    obtain ⟨z, z', R, γ, f, hz, hz', -, -, -, hR, -, hγ, h1, h2, h3, h4⟩ := hx.exists_homotopy
    have h5 := hΓ.range_subset (Or.inl hz) hR hγ
    exact ⟨f, h1, fun y hy U hU hU' => h2 y hy U hU (h5.trans hU'), h3, fun y hy => h5 (h4 y hy)⟩
  choose F F1 F2 F3 F4 using key
  let f : ℝ → X.S → Q := fun t y => if h : B.IsTrivialCyl (c y) then F (c y) h (projIcc 0 1 zero_le_one t) y else B.u y
  have hct : ∀ y, B.IsTrivialCyl y → B.IsTrivialCyl (c y) := fun y hy => hy.of_mem (connectedComponent_eq (hc y) ▸ mem_connectedComponent)
  have hf : ∀ x, ∀ hx : B.IsTrivialCyl x, ∀ w ∈ connectedComponent x, ∀ t, f t w = F (c x) (hct x hx) (projIcc 0 1 zero_le_one t) w := fun x hx w hw t => by
    have h1 := hc' x w hw
    have h2 : ∀ x' (h : c w = x') (hx' : B.IsTrivialCyl x'), f t w = F x' hx' (projIcc 0 1 zero_le_one t) w := by
      rintro x' rfl hx'; exact dif_pos hx'
    exact h2 _ h1 _
  have hself : ∀ y : X.S, y ∈ connectedComponent y := fun y => mem_connectedComponent
  refine ⟨f, ?_, fun y hy hyP => ?_, fun y hy hyP => ?_, fun z hz ht U hU hU' => ?_⟩
  · rintro ⟨t, y⟩ ⟨ht, hy, hyP⟩
    have h1 := F1 (c y) (hct y hy)
    have h2 : ContinuousOn (fun p : ℝ × X.S => F (c y) (hct y hy) (projIcc 0 1 zero_le_one p.1) p.2) (univ ×ˢ (connectedComponent (c y) \ B.punct)) :=
      h1.comp (f := fun p : ℝ × X.S => (projIcc 0 1 zero_le_one p.1, p.2))
        ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => ⟨mem_univ _, hp.2⟩
    have h3 : ∀ᶠ p : ℝ × X.S in 𝓝 (t, y), p.2 ∈ connectedComponent y :=
      continuousAt_snd.preimage_mem_nhds (isOpen_connectedComponent.mem_nhds (hself y))
    have hcy : connectedComponent (c y) = connectedComponent y := connectedComponent_eq (hc y)
    have h4 : ContinuousWithinAt (fun p : ℝ × X.S => F (c y) (hct y hy) (projIcc 0 1 zero_le_one p.1) p.2)
        (Icc 0 1 ×ˢ ({y | B.IsTrivialCyl y} \ B.punct)) (t, y) := by
      refine (h2 (t, y) ⟨mem_univ _, hc y, hyP⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3] with p p1 p2 using ⟨mem_univ _, hcy ▸ p2, p1.2.2⟩
    refine h4.congr_of_eventuallyEq ?_ (show uncurry f (t, y) = _ from hf y hy y (hself y) t)
    filter_upwards [nhdsWithin_le_nhds h3] with p p1 using hf y hy p.2 p1 p.1
  · rw [hf y hy y (hself y), projIcc_left]; exact F3 _ _ y ⟨hc y, hyP⟩
  · rw [hf y hy y (hself y), projIcc_right]; exact F4 _ _ y ⟨hc y, hyP⟩
  · filter_upwards [F2 (c z) (hct z ht) z ⟨hz, hc z⟩ U hU hU', nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds (hself z))] with w h1 h2 t _
    rw [hf z ht w h2]; exact h1 _

/-- **The same for all maps near the given one.** Let `r` deform the neighbourhood `W` onto the loops. There are a neighbourhood `𝒰` of the diagonal and a
subset `A` of the surface, a neighbourhood of all punctures and of all points off the trivial cylinders, such that each map `u₁` with `(u, u₁) ∈ 𝒰` is homotopic on the
trivial cylinders to a map with values in `W`, and the homotopy has values in `W` over `A`. -/
theorem exists_nearTrivialization [T2Space Q] [CompactSpace Q] [Nonempty Q] {Γ : Set (EmbeddedLoop E Q)} (hΓf : Γ.Finite) (hΓ : B.HasLoops Γ)
    (hu : ContinuousOn B.u B.punctᶜ) {W : Set Q} (hW : IsOpen W) (hΓW : loopSet Γ ∅ ⊆ W) :
    ∃ (𝒰 : Set (Q × Q)) (A : Set X.S), IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧ (∀ z ∈ B.punct, A ∈ 𝓝 z) ∧ (∀ z, ¬ B.IsTrivialCyl z → A ∈ 𝓝 z) ∧
      ∀ u₁ : X.S → Q, ContinuousOn u₁ B.punctᶜ → (∀ p ∉ B.punct, (B.u p, u₁ p) ∈ 𝒰) → ∃ Φ : ℝ → X.S → Q,
        ContinuousOn (uncurry Φ) (Icc 0 1 ×ˢ ({y | B.IsTrivialCyl y} \ B.punct)) ∧ (∀ y, B.IsTrivialCyl y → y ∉ B.punct → Φ 0 y = u₁ y) ∧
        (∀ y, B.IsTrivialCyl y → y ∉ B.punct → Φ 1 y ∈ W) ∧
        ∀ y ∈ A, B.IsTrivialCyl y → y ∉ B.punct → ∀ t ∈ Icc (0 : ℝ) 1, Φ t y ∈ W := by
  classical
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_trivialization hΓ
  obtain ⟨V, hV, b1, b2⟩ := normal_exists_closure_subset (isClosed_loopSet_empty hΓf) hW hΓW
  obtain ⟨𝒰, G, hU, hdiag, hGc, hG0, hG1, hGW⟩ := exists_shortHomotopy E (isClosed_closure (s := V)) hW b2
  have hcl : IsClopen {y | B.IsTrivialCyl y} := isClopen_trivialCyl
  refine ⟨𝒰, {y | B.IsTrivialCyl y → y ∉ B.punct → ∀ t ∈ Icc (0 : ℝ) 1, f t y ∈ V}, hU, hdiag, fun z hz => ?_, fun z hz => ?_, fun u₁ hu₁ hn => ?_⟩
  · by_cases ht : B.IsTrivialCyl z
    · filter_upwards [eventually_nhdsWithin_iff.1 (f4 z hz ht V hV b1)] with y hy _ hyP
      exact hy fun h => hyP (by rw [show y = z from h]; exact hz)
    · filter_upwards [hcl.compl.isOpen.mem_nhds ht] with y hy h using absurd h hy
  · filter_upwards [hcl.compl.isOpen.mem_nhds hz] with y hy h using absurd h hy
  · let h₁ : ℝ × X.S → Q := fun p => G (1 - p.1) (B.u p.2) (u₁ p.2)
    have c1 : ContinuousOn h₁ (Icc 0 1 ×ˢ ({y | B.IsTrivialCyl y} \ B.punct)) := by
      refine hGc.comp (f := fun p : ℝ × X.S => (1 - p.1, B.u p.2, u₁ p.2)) ?_ fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hn _ hp.2.2⟩
      exact ((continuous_const.sub continuous_fst).continuousOn).prodMk ((hu.comp continuousOn_snd fun p hp => hp.2.2).prodMk
        (hu₁.comp continuousOn_snd fun p hp => hp.2.2))
    refine ⟨fun t y => if t ≤ 1 / 2 then h₁ (2 * t, y) else uncurry f (2 * t - 1, y), continuousOn_concat c1 f1 fun y hy => ?_, fun y hy hyP => ?_,
      fun y hy hyP => ?_, fun y hyA hy hyP t ht => ?_⟩
    · simp only [h₁, sub_self, hG0]; exact (f2 y hy.1 hy.2).symm
    · norm_num [h₁, hG1]
    · norm_num; exact hΓW (f3 y hy hyP)
    · have h2 := hyA hy hyP
      by_cases h3 : t ≤ 1 / 2
      · simp only [if_pos h3]
        refine hGW _ _ (hn y hyP) (subset_closure ?_) _ ⟨by linarith, by linarith [ht.1]⟩
        rw [← f2 y hy hyP]; exact h2 0 ⟨le_rfl, zero_le_one⟩
      · simp only [if_neg h3]
        exact b2 (subset_closure (h2 _ ⟨by linarith, by linarith [ht.2]⟩))

end One

end BuildingData

/-! ## 2. Homotopies on the glued surface -/

section Glue

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

namespace MultiDisks

/-- **A homotopy on the glued surface.** `Φ` is a homotopy of `u₁` on the part `T` of `S`, with values in `W` over a neighbourhood `A` of the glued discs and of the
points `P`; the map `v` on the glued surface is `u₁` on the core, and maps the necks to `W`. -/
theorem exists_glued_homotopy {P T A : Set (NodedSurface.sigma Y).S} {C' : Set (𝒟.glued a hk).S} (hP : P.Finite)
    (hT : IsOpen T) (hCT : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ C' → p ∈ T) (hA : IsOpen A) (hPA : P ⊆ A) (hdA : (𝒟.core a)ᶜ ⊆ A)
    {W : Set Q} {u₁ : (NodedSurface.sigma Y).S → Q} {v : (𝒟.glued a hk).S → Q} (hv : ∀ ζ ∈ C', ζ ∉ 𝒟.proj a hk '' (P ∩ 𝒟.dom a) → ContinuousAt v ζ)
    (hcore : ∀ p ∈ 𝒟.core a, p ∉ P → v (𝒟.proj a hk p) = u₁ p) (hneck : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∈ C' → v (𝒟.proj a hk p) ∈ W)
    {Φ : ℝ → (NodedSurface.sigma Y).S → Q} (h1 : ContinuousOn (uncurry Φ) (Icc 0 1 ×ˢ (T \ P))) (h2 : ∀ y ∈ T, y ∉ P → Φ 0 y = u₁ y)
    (h3 : ∀ y ∈ T, y ∉ P → Φ 1 y ∈ W) (h4 : ∀ y ∈ A, y ∈ T → y ∉ P → ∀ t ∈ Icc (0 : ℝ) 1, Φ t y ∈ W) :
    ∃ F : ℝ → (𝒟.glued a hk).S → Q, ContinuousOn (uncurry F) (Icc 0 1 ×ˢ (C' \ 𝒟.proj a hk '' (P ∩ 𝒟.dom a))) ∧
      (∀ ζ ∈ C' \ 𝒟.proj a hk '' (P ∩ 𝒟.dom a), F 0 ζ = v ζ) ∧ (∀ ζ ∈ C' \ 𝒟.proj a hk '' (P ∩ 𝒟.dom a), F 1 ζ ∈ W) ∧
      ∀ ζ ∈ C' ∩ 𝒟.proj a hk '' (P ∩ 𝒟.dom a), ∀ᶠ y in 𝓝[≠] ζ, ∀ t ∈ Icc (0 : ℝ) 1, F t y = v y := by
  classical
  -- the cut-off: `0` near the discs and the punctures, `1` off `A`
  have hZ : IsClosed ((𝒟.core a)ᶜ ∪ P) := isOpen_core.isClosed_compl.union hP.isClosed
  obtain ⟨V, hV, b1, b2⟩ := normal_exists_closure_subset hZ hA (union_subset hdA hPA)
  obtain ⟨l, l0, l1, l2⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure (s := V)) hA.isClosed_compl
    (disjoint_compl_right_iff_subset.2 b2)
  have hrep : ∀ p ∈ 𝒟.core a, BuildingData.rep hk (𝒟.proj a hk p) = p := fun p hp =>
    (eq_of_proj_eq hk hp (BuildingData.rep_mem hk _) (BuildingData.proj_rep hk _).symm).symm
  have hrep' : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → BuildingData.rep hk (𝒟.proj a hk p) ∉ 𝒟.core a := fun p hp hpc h =>
    hpc (eq_of_proj_eq hk h hp (BuildingData.proj_rep hk _) ▸ h)
  let F : ℝ → (𝒟.glued a hk).S → Q := fun t ζ => if BuildingData.rep hk ζ ∈ 𝒟.core a then Φ (t * l (BuildingData.rep hk ζ)) (BuildingData.rep hk ζ) else v ζ
  have F1 : ∀ t, ∀ p ∈ 𝒟.core a, F t (𝒟.proj a hk p) = Φ (t * l p) p := fun t p hp => by
    simp only [F, hrep p hp, if_pos hp]
  have F2 : ∀ t, ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → F t (𝒟.proj a hk p) = v (𝒟.proj a hk p) := fun t p hp hpc => by
    simp only [F, if_neg (hrep' p hp hpc)]
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, t * l p ∈ Icc (0 : ℝ) 1 := fun t ht p => ⟨mul_nonneg ht.1 (l2 p).1, mul_le_one₀ ht.2 (l2 p).1 (l2 p).2⟩
  -- near the discs and the punctures the homotopy is constant
  have F3 : ∀ t, ∀ p ∈ V, p ∈ 𝒟.dom a → p ∈ T → p ∉ P → F t (𝒟.proj a hk p) = v (𝒟.proj a hk p) := fun t p hpV hp hpT hpP => by
    by_cases hpc : p ∈ 𝒟.core a
    · have h5 : l p = 0 := l0 (subset_closure hpV)
      rw [F1 t p hpc, h5, mul_zero, h2 p hpT hpP, hcore p hpc hpP]
    · exact F2 t p hp hpc
  have hnP : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∉ 𝒟.proj a hk '' (P ∩ 𝒟.dom a) → p ∉ P := fun p hp h hpP => h ⟨p, ⟨hpP, hp⟩, rfl⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, ζ⟩ ⟨ht, hζ, hζP⟩
    obtain ⟨p, hp, rfl⟩ := exists_rep hk ζ
    have hpP := hnP p hp hζP
    have hpT := hCT p hp hζ
    have hTP : ∀ᶠ q in 𝓝 p, q ∈ 𝒟.dom a ∧ q ∈ T ∧ q ∉ P :=
      Filter.Eventually.and (isOpen_dom.mem_nhds hp) (Filter.Eventually.and (hT.mem_nhds hpT) (hP.isClosed.isOpen_compl.mem_nhds hpP))
    -- continuity is read on `S`
    suffices h : Tendsto (fun q : ℝ × (NodedSurface.sigma Y).S => F q.1 (𝒟.proj a hk q.2)) (𝓝[Icc 0 1] t ×ˢ 𝓝 p) (𝓝 (F t (𝒟.proj a hk p))) by
      have h5 : 𝓝[Icc 0 1 ×ˢ (C' \ 𝒟.proj a hk '' (P ∩ 𝒟.dom a))] (t, 𝒟.proj a hk p) ≤ 𝓝[Icc 0 1] t ×ˢ (𝓝 p).map (𝒟.proj a hk) := by
        rw [nhdsWithin_prod_eq, map_nhds_proj hk hp]
        exact prod_mono le_rfl nhdsWithin_le_nhds
      refine Tendsto.mono_left ?_ h5
      rw [← Filter.map_id (f := 𝓝[Icc 0 1] t), Filter.prod_map_map_eq]
      exact tendsto_map'_iff.2 h
    by_cases hpV : p ∈ V
    · have h5 : Tendsto (fun q : ℝ × (NodedSurface.sigma Y).S => v (𝒟.proj a hk q.2)) (𝓝[Icc 0 1] t ×ˢ 𝓝 p) (𝓝 (v (𝒟.proj a hk p))) :=
        ((hv _ hζ hζP).tendsto.comp (continuousAt_proj hk hp).tendsto).comp tendsto_snd
      rw [F3 t p hpV hp hpT hpP]
      refine h5.congr' ?_
      filter_upwards [tendsto_snd.eventually (hTP.and (hV.mem_nhds hpV))] with q hq using (F3 q.1 q.2 hq.2 hq.1.1 hq.1.2.1 hq.1.2.2).symm
    · have hpc : p ∈ 𝒟.core a := by by_contra h; exact hpV (b1 (Or.inl h))
      have h5 : Tendsto (fun q : ℝ × (NodedSurface.sigma Y).S => (q.1 * l q.2, q.2)) (𝓝[Icc 0 1] t ×ˢ 𝓝 p) (𝓝[Icc 0 1 ×ˢ (T \ P)] (t * l p, p)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h6 : Tendsto (fun q : ℝ × (NodedSurface.sigma Y).S => (q.1 * l q.2, q.2)) (𝓝 (t, p)) (𝓝 (t * l p, p)) :=
            (show Continuous fun q : ℝ × (NodedSurface.sigma Y).S => (q.1 * l q.2, q.2) by fun_prop).tendsto (t, p)
          refine h6.mono_left ?_
          rw [nhds_prod_eq]; exact prod_mono nhdsWithin_le_nhds le_rfl
        · filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Icc (0 : ℝ) 1) (a := t)), tendsto_snd.eventually hTP] with q q1 q2 using
            ⟨hI _ q1 _, q2.2.1, q2.2.2⟩
      have h7 := (h1 (t * l p, p) ⟨hI t ht p, hpT, hpP⟩).tendsto.comp h5
      rw [F1 t p hpc]
      refine h7.congr' ?_
      filter_upwards [tendsto_snd.eventually (isOpen_core.mem_nhds hpc)] with q hq using (F1 q.1 q.2 hq).symm
  · rintro ζ ⟨hζ, hζP⟩
    obtain ⟨p, hp, rfl⟩ := exists_rep hk ζ
    by_cases hpc : p ∈ 𝒟.core a
    · rw [F1 0 p hpc, zero_mul, h2 p (hCT p hp hζ) (hnP p hp hζP), hcore p hpc (hnP p hp hζP)]
    · exact F2 0 p hp hpc
  · rintro ζ ⟨hζ, hζP⟩
    obtain ⟨p, hp, rfl⟩ := exists_rep hk ζ
    have hpP := hnP p hp hζP
    by_cases hpc : p ∈ 𝒟.core a
    · rw [F1 1 p hpc, one_mul]
      by_cases hpA : p ∈ A
      · exact h4 p hpA (hCT p hp hζ) hpP _ (l2 p)
      · have h5 : l p = 1 := l1 hpA
        rw [h5]; exact h3 p (hCT p hp hζ) hpP
    · rw [F2 1 p hp hpc]; exact hneck p hp hpc hζ
  · rintro _ ⟨hζ, p, ⟨hpP, hp⟩, rfl⟩
    rw [eventually_nhdsWithin_iff, eventually_nhds_proj hk hp]
    have h5 : ∀ᶠ q in 𝓝 p, q ≠ p → q ∉ P := by
      have h6 := (hP.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl.mem_nhds (show p ∈ (P \ {p})ᶜ from fun h => h.2 rfl)
      filter_upwards [h6] with q hq h7 h8 using hq ⟨h8, h7⟩
    filter_upwards [hV.mem_nhds (b1 (Or.inr hpP)), isOpen_dom.mem_nhds hp, hT.mem_nhds (hCT p hp hζ), h5] with q q1 q2 q3 q4 q5 t _
    exact F3 t q q1 q2 q3 (q4 fun h => q5 (congrArg _ h))

/-- **The necks of a component lie near the orbits.** The necks are mapped to `W ∪ O`, with disjoint open sets `W` and `O`, and the core near the discs is mapped to `W`. Then
the necks are mapped to `W`. -/
theorem neck_mem {P A : Set (NodedSurface.sigma Y).S} {ζ : (𝒟.glued a hk).S} (hP : P.Finite) (hPc : P ∩ 𝒟.dom a ⊆ 𝒟.core a)
    (hA : IsOpen A) (hdA : (𝒟.core a)ᶜ ⊆ A) {W O : Set Q} (hW : IsOpen W) (hO : IsOpen O) (hWO : Disjoint W O) {v : (𝒟.glued a hk).S → Q}
    (hv : ∀ ζ' ∈ connectedComponent ζ, ζ' ∉ 𝒟.proj a hk '' (P ∩ 𝒟.dom a) → ContinuousAt v ζ')
    (hneck : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∈ connectedComponent ζ → v (𝒟.proj a hk p) ∈ W ∪ O)
    (hcore : ∀ p ∈ 𝒟.core a, p ∈ A → p ∉ P → 𝒟.proj a hk p ∈ connectedComponent ζ → v (𝒟.proj a hk p) ∈ W)
    (hne : ∃ p ∈ 𝒟.core a, 𝒟.proj a hk p ∈ connectedComponent ζ) :
    ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∈ connectedComponent ζ → v (𝒟.proj a hk p) ∈ W := by
  have : LocallyConnectedSpace (𝒟.glued a hk).S := ChartedSpace.locallyConnectedSpace E2 (𝒟.glued a hk).S
  have hC : IsClopen (connectedComponent ζ) := isClopen_connectedComponent
  let S : Set (𝒟.glued a hk).S := {ζ' | ζ' ∈ connectedComponent ζ ∧ (∃ p ∈ 𝒟.dom a, p ∉ 𝒟.core a ∧ 𝒟.proj a hk p = ζ') ∧ v ζ' ∈ O}
  have hnot : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∉ 𝒟.proj a hk '' (P ∩ 𝒟.dom a) := by
    rintro p hp hpc ⟨q, hq, h⟩
    exact hpc (eq_of_proj_eq hk (hPc hq) hp h ▸ hPc hq)
  have hcoreS : ∀ p ∈ 𝒟.core a, 𝒟.proj a hk p ∉ S := by
    rintro p hp ⟨-, ⟨q, hq, hqc, h⟩, -⟩
    exact hqc (eq_of_proj_eq hk hp hq h.symm ▸ hp)
  have hS : IsClopen S := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun ζ' hζ' => ?_⟩, isOpen_iff_mem_nhds.2 ?_⟩
    · by_cases hζC : ζ' ∈ connectedComponent ζ
      · obtain ⟨p, hp, rfl⟩ := exists_rep hk ζ'
        by_cases hpc : p ∈ 𝒟.core a
        · refine (eventually_nhds_proj hk hp).2 ?_
          filter_upwards [isOpen_core.mem_nhds hpc] with q hq using hcoreS q hq
        · have h1 : v (𝒟.proj a hk p) ∈ W := (hneck p hp hpc hζC).resolve_right fun h => hζ' ⟨hζC, ⟨p, hp, hpc, rfl⟩, h⟩
          filter_upwards [(hv _ hζC (hnot p hp hpc)).preimage_mem_nhds (hW.mem_nhds h1)] with ζ'' h2 h3 using disjoint_left.1 hWO h2 h3.2.2
      · filter_upwards [hC.compl.isOpen.mem_nhds hζC] with ζ'' h1 h2 using h1 h2.1
    · rintro _ ⟨hζC, ⟨p, hp, hpc, rfl⟩, hpO⟩
      have hpP : p ∉ P := fun h => hpc (hPc ⟨h, hp⟩)
      have h1 := (hC.isOpen.mem_nhds hζC)
      have h2 := (hv _ hζC (hnot p hp hpc)).preimage_mem_nhds (hO.mem_nhds hpO)
      refine (eventually_nhds_proj hk hp).2 ?_
      filter_upwards [(eventually_nhds_proj hk hp).1 h1, (eventually_nhds_proj hk hp).1 h2, isOpen_dom.mem_nhds hp, hA.mem_nhds (hdA hpc),
        hP.isClosed.isOpen_compl.mem_nhds hpP] with q q1 q2 q3 q4 q5
      exact ⟨q1, ⟨q, q3, fun h => disjoint_left.1 hWO (hcore q h q4 q5 q1) q2, rfl⟩, q2⟩
  intro p hp hpc hζC
  refine (hneck p hp hpc hζC).resolve_right fun h => ?_
  obtain ⟨q, hq, hqC⟩ := hne
  have h1 := isPreconnected_connectedComponent.subset_isClopen hS ⟨_, hζC, hζC, ⟨p, hp, hpc, rfl⟩, h⟩
  exact hcoreS q hq (h1 hqC)

/-! ## 3. The constituents of a component -/

/-- For a glued pair there are points on the two discs which are identified. -/
theorem exists_rel_of_nodes {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (h0 : a.at' z ≠ 0) :
    ∃ p q, 𝒟.Rel a p q ∧ p ∈ connectedComponent z ∧ q ∈ connectedComponent z' := by
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h
  rw [a.at_mk] at h0
  have h1 : (a c).at' x = expPolar ((cyl ((a c).at' x)).1, (cyl ((a c).at' x)).2) := (expPolar_cyl h0).symm
  have h2 : 0 < (cyl ((a c).at' x)).1 := by
    have h3 := (a c).norm_lt x
    rw [← cyl_fst h0, Real.exp_lt_one_iff] at h3
    have := Real.pi_pos
    nlinarith
  set R := (cyl ((a c).at' x)).1
  have h3 := (rel_polar_iff (𝒟 := 𝒟) x (s := R / 2) (t := (cyl ((a c).at' x)).2) (s' := -(R / 2)) (t' := 0) h1 (by linarith) (by linarith)).2
    ⟨by ring, 0, by simp⟩
  refine ⟨_, _, h3, ?_, ?_⟩
  · refine (isPreconnected_disc (𝒟 := 𝒟) c x).subset_connectedComponent ⟨x.1, SmallDiskStructure.self_mem_cdisk x zero_le_one, rfl⟩ ⟨_, ?_, rfl⟩
    refine SmallDiskStructure.pt_mem_cdisk ?_ ?_ <;>
      (rw [General.norm_expPolar', Real.exp_le_one_iff]; have := Real.pi_pos; nlinarith)
  · refine (isPreconnected_disc (𝒟 := 𝒟) c (partner x)).subset_connectedComponent
      ⟨_, SmallDiskStructure.self_mem_cdisk (partner x) zero_le_one, rfl⟩ ⟨_, ?_, rfl⟩
    refine SmallDiskStructure.pt_mem_cdisk ?_ ?_ <;>
      (rw [General.norm_expPolar', Real.exp_le_one_iff]; have := Real.pi_pos; simp only [Prod.fst_neg]; nlinarith)

/-- The two points of a glued pair belong to the same component of the glued surface. -/
theorem mem_lift_iff {C : Set (NodedSurface.sigma Y).S} {C' : Set (𝒟.glued a hk).S} (hC : IsClopen C)
    (h : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ C' ↔ p ∈ C) {z z' : (NodedSurface.sigma Y).S} (hz : s(z, z') ∈ (NodedSurface.sigma Y).nodes)
    (h0 : a.at' z ≠ 0) : z ∈ C ↔ z' ∈ C := by
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_rel_of_nodes (𝒟 := 𝒟) hz h0
  have key : ∀ {x y : (NodedSurface.sigma Y).S}, y ∈ connectedComponent x → (x ∈ C ↔ y ∈ C) := fun {x y} hy =>
    ⟨fun hx => hC.connectedComponent_subset hx hy, fun hy' => hC.connectedComponent_subset hy' (connectedComponent_eq hy ▸ mem_connectedComponent)⟩
  rw [key hp, key hq, ← h p hpq.mem_dom, ← h q hpq.symm.mem_dom, hpq.proj_eq hk]

end MultiDisks

namespace BuildingData

variable {B : BuildingData H (NodedSurface.sigma Y)}

/-- The orbit at the punctures of the component of `y`, if there is only one. -/
def cylOrbit {X : NodedSurface} (B : BuildingData H X) (y : X.S) : OrbitsStar H :=
  open Classical in if h : ∃ R, ∀ w ∈ B.punct ∩ connectedComponent y, B.orbit w = R then h.choose else none

theorem isLocallyConstant_cylOrbit {X : NodedSurface} (B : BuildingData H X) : IsLocallyConstant B.cylOrbit := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with w hw
  unfold cylOrbit
  rw [connectedComponent_eq hw]

theorem IsTrivialCyl.cylOrbit_eq {X : NodedSurface} {B : BuildingData H X} {w : X.S} (ht : B.IsTrivialCyl w) (hw : w ∈ B.punct) :
    B.cylOrbit w = B.orbit w := by
  obtain ⟨z, z', R, γ, f, -, -, -, -, h1, h2, h3, -⟩ := ht.exists_homotopy
  have h : ∃ R, ∀ y ∈ B.punct ∩ connectedComponent w, B.orbit y = R := ⟨some R, fun y hy => by
    rw [h1] at hy
    rcases hy with rfl | rfl <;> assumption⟩
  unfold cylOrbit
  rw [dif_pos h]
  exact (h.choose_spec w ⟨hw, mem_connectedComponent⟩).symm

/-- **The ends of a glued component** whose constituents are trivial cylinders: a positive and a negative puncture of `B` in the core, on the
highest and on the lowest constituent, with the same orbit. -/
theorem IsBuilding.exists_ends {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ) (hfree : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a)
    {C : Set (NodedSurface.sigma Y).S} (hC : IsClopen C) {ζ : (𝒟.glued a hk).S} (h : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ ↔ p ∈ C)
    (ht : ∀ y ∈ C, B.IsTrivialCyl y) : ∃ z ∈ B.posAll, ∃ z' ∈ B.negAll, z ∈ 𝒟.core a ∧ z' ∈ 𝒟.core a ∧ z ∈ C ∧ z' ∈ C ∧ z ≠ z' ∧
      ∃ P, B.orbit z = some P ∧ B.orbit z' = some P := by
  classical
  have : LocallyConnectedSpace (NodedSurface.sigma Y).S := ChartedSpace.locallyConnectedSpace E2 (NodedSurface.sigma Y).S
  have hfl : ∀ {y w : (NodedSurface.sigma Y).S}, w ∈ connectedComponent y → B.floor w = B.floor y := fun {y w} hw =>
    hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hw mem_connectedComponent
  obtain ⟨p₀, hp₀, hp₀'⟩ := MultiDisks.exists_rep hk ζ
  have hne : (B.floor '' C).Nonempty := ⟨_, p₀, (h p₀ hp₀).1 (hp₀' ▸ mem_connectedComponent), rfl⟩
  have hfin : (B.floor '' C).Finite := (finite_Iic B.top).subset (by rintro _ ⟨y, -, rfl⟩; exact hB.floor_le y)
  -- the highest constituent
  obtain ⟨z, hz, hzc, hzC⟩ : ∃ z ∈ B.posAll, z ∈ 𝒟.core a ∧ z ∈ C := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hmax⟩ := exists_max_image (B.floor '' C) id hfin hne
    obtain ⟨-, z, hz, z', -, -, hsp, -⟩ := ht y hy
    have hzy : z ∈ connectedComponent y := (hsp.symm ▸ mem_insert z _ : z ∈ B.special ∩ connectedComponent y).2
    have hzC := hC.connectedComponent_subset hy hzy
    refine ⟨z, hz, ?_, hzC⟩
    rcases hz with hz | ⟨w, hw⟩
    · exact hfree (Or.inr hz)
    · by_cases h0 : a.at' z = 0
      · exact (mem_core_of_nodes hw.1 h0).1
      · have h1 := (MultiDisks.mem_lift_iff hk hC h hw.1 h0).1 hzC
        have h2 : B.floor w ≤ B.floor y := hmax _ ⟨w, h1, rfl⟩
        have h3 := hw.2
        rw [hfl hzy] at h3
        omega
  -- the lowest constituent
  obtain ⟨z', hz', hzc', hzC'⟩ : ∃ z ∈ B.negAll, z ∈ 𝒟.core a ∧ z ∈ C := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hmin⟩ := exists_min_image (B.floor '' C) id hfin hne
    obtain ⟨-, z', -, z, hz, -, hsp, -⟩ := ht y hy
    have hzy : z ∈ connectedComponent y := (hsp.symm ▸ mem_insert_of_mem z' rfl : z ∈ B.special ∩ connectedComponent y).2
    have hzC := hC.connectedComponent_subset hy hzy
    refine ⟨z, hz, ?_, hzC⟩
    rcases hz with hz | ⟨w, hw⟩
    · exact hfree (Or.inl (Or.inl hz))
    · by_cases h0 : a.at' w = 0
      · exact (mem_core_of_nodes hw.1 h0).2
      · have h1 := (MultiDisks.mem_lift_iff hk hC h hw.1 h0).2 hzC
        have h2 : B.floor y ≤ B.floor w := hmin _ ⟨w, h1, rfl⟩
        have h3 := hw.2
        rw [hfl hzy] at h3
        omega
  refine ⟨z, hz, z', hz', hzc, hzc', hzC, hzC', fun e => disjoint_left.1 hB.disjoint_punct hz (e ▸ hz'), ?_⟩
  -- the orbits agree at the interfaces
  have hloc : IsLocallyConstant fun y => if y ∈ C then B.cylOrbit y else none := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases hy : y ∈ C
    · filter_upwards [hC.isOpen.mem_nhds hy, (IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_cylOrbit B) y] with w h1 h2
      rw [if_pos h1, if_pos hy, h2]
    · filter_upwards [hC.compl.isOpen.mem_nhds hy] with w h1
      rw [if_neg h1, if_neg hy]
  have hnp : ∀ y ∈ C, y ∈ (NodedSurface.sigma Y).nodalPts → y ∈ B.punct := fun y hy hn => by
    obtain ⟨z, z', R, γ, f, h1, h2, -, h3, -⟩ := (ht y hy).exists_homotopy
    have h4 : y ∈ B.special ∩ connectedComponent y := ⟨Or.inr hn, mem_connectedComponent⟩
    rw [h3] at h4
    rcases h4 with rfl | rfl
    exacts [Or.inl h1, Or.inr h2]
  have hpair : ∀ y y', s(y, y') ∈ (NodedSurface.sigma Y).nodes → y ∈ B.punct → B.orbit y = B.orbit y' := fun y y' hn hy => by
    have huniq : ∀ {w}, s(y, w) ∈ (NodedSurface.sigma Y).nodes → w = y' := fun {w} hw => by
      have h1 := (NodedSurface.sigma Y).disjoint _ hw _ hn y (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      exact Sym2.congr_right.1 h1
    have hyn : y ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, hn, Sym2.mem_mk_left _ _⟩
    rcases hy with (hy | ⟨w, hw⟩) | (hy | ⟨w, hw⟩)
    · exact absurd hyn (disjoint_left.1 hB.free_nodal (Or.inr hy))
    · rw [← huniq hw.1]; exact hB.orbit_iface _ _ hw
    · exact absurd hyn (disjoint_left.1 hB.free_nodal (Or.inl (Or.inl hy)))
    · have h1 := huniq (w := w) (by rw [Sym2.eq_swap]; exact hw.1)
      rw [← h1]; exact (hB.orbit_iface _ _ hw).symm
  obtain ⟨g, hg, hg'⟩ := MultiDisks.exists_descend (𝒟 := 𝒟) (a := a) hk hloc fun y y' hn h0 => by
    have h1 := MultiDisks.mem_lift_iff hk hC h hn h0
    by_cases hy : y ∈ C
    · have hy' := h1.1 hy
      have hyP := hnp y hy ⟨_, hn, Sym2.mem_mk_left _ _⟩
      have hyP' := hnp y' hy' ⟨_, hn, Sym2.mem_mk_right _ _⟩
      simp only [if_pos hy, if_pos hy']
      rw [(ht y hy).cylOrbit_eq hyP, (ht y' hy').cylOrbit_eq hyP', hpair y y' hn hyP]
    · simp only [if_neg hy, if_neg fun h2 => hy (h1.2 h2)]
  have hzd := MultiDisks.core_subset_dom hzc
  have hzd' := MultiDisks.core_subset_dom hzc'
  have h1 := hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent ((h z hzd).2 hzC) ((h z' hzd').2 hzC')
  rw [hg' z hzd, hg' z' hzd'] at h1
  simp only [if_pos hzC, if_pos hzC'] at h1
  rw [(ht z hzC).cylOrbit_eq (Or.inl hz), (ht z' hzC').cylOrbit_eq (Or.inr hz')] at h1
  obtain ⟨P, hP⟩ := hB.exists_orbit (z := z) (Or.inl hz)
  exact ⟨P, hP, h1 ▸ hP⟩

end BuildingData

end Glue

end SFT
