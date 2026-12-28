import SFT.Invariance.SphereFibres
import SFT.Invariance.SpherePairForm

/-!
# The pull-back of a multisection along the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 13.2, 14 and 15.

Let `X` be a chart which is adapted to the marked sphere, and `X_q` the chart with the constant map `q` on the sphere.

* `ChartData.IsSphereChart.exists_glue`: the isomorphisms of the glued buildings, with the forms.
* `chartSphereMap`: the map `ρ_q` from `X` to `X_q` with all its properties.
* **`isOver_viaSphere`**: if `Λ` belongs to the class over `𝒰`, then `Λ ∘ r_q` belongs to the class over the set of all `α` with `r_q(α) ∈ 𝒰`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

/-! ## 1. The glued buildings of the two charts -/

variable {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
  (D : X.FormData) (D' : (hX.chartU hq u1 u2 u3 u4).FormData)

set_option maxHeartbeats 4000000 in
/-- **The isomorphism of the glued buildings**, and the forms along them. -/
theorem exists_glue {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q p ∈ (hX.chartU hq u1 u2 u3 u4).O) (hs : (glued p hp).sphereSet = pr p '' X.sph) (h : (glued p hp).IsMarked) :
    ∃ f : Building.Iso ((glued p hp).setSphere h q) (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) hp'),
      (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), f.φ.φ (pr p y) = pr (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) y) ∧
      ∀ (ξ' : X.Fm 0) (hξ' : ξ' ∈ D'.model.fib ⟨hX.rep q p, hp'⟩), ∃ hξ : hX.cutOp 0 ξ' ∈ D.model.fib ⟨p, hp⟩, SphereZero (D.formOf ⟨p, hp⟩ (hX.cutOp 0 ξ') hξ) ∧
        (SphereZero (D'.formOf ⟨hX.rep q p, hp'⟩ ξ' hξ') → f.actCLE ((glued p hp).setSphereForm h q (D.formOf ⟨p, hp⟩ (hX.cutOp 0 ξ') hξ)) = D'.formOf ⟨hX.rep q p, hp'⟩ ξ' hξ') := by
  obtain ⟨f, hf, h1⟩ := hX.exists_iso_formU hq u1 u2 u3 u4 D D' hp hp' hs h
  have hf' : ∀ y, f.φ.φ (pr p y) = pr (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) y := fun y => (hf (pr p y)).trans (hX.pr_chartU hq u1 u2 u3 u4 p hp' y)
  have hs' : (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) hp').sphereSet = pr (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) '' (hX.chartU hq u1 u2 u3 u4).sph := by
    have h3 : ∀ ζ, f.φ.φ ζ ∈ (glued (X := hX.chartU hq u1 u2 u3 u4) (hX.rep q p) hp').sphereSet ↔ ζ ∈ pr p '' X.sph := fun ζ => (mem_sphereSet_iso f).trans (Set.ext_iff.1 ((sphereSet_setSphere h).trans hs) ζ)
    ext ζ
    obtain ⟨ζ, rfl⟩ := f.φ.surjective ζ
    refine (h3 ζ).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (hX.sph_chart hq).superset hy, (hf' y).symm⟩
    · rintro ⟨y, hy, h4⟩
      exact ⟨y, (hX.sph_chart hq).subset hy, f.φ.injective ((hf' y).trans h4)⟩
  refine ⟨f, fun y _ => hf' y, fun ξ' hξ' => ?_⟩
  have h2 := hX.cutOp_mem_back hq u1 u2 u3 u4 D D' hp hp' hξ'
  refine ⟨h2, hX.sphereZero_cutOp D hp hs h2, fun hz => (h1 _ h2).trans ?_⟩
  exact formOf_congr D' ((hX.cutOp_cutOp ξ').trans (hX.cutOp_eq_self_chart hq u1 u2 u3 u4 D' hp' hs' hξ' hz)) _ hξ'

end ChartData.IsSphereChart

set_option maxHeartbeats 1000000 in
/-- **The map `ρ_q` between a chart which is adapted to the marked sphere and the chart with the value `q`.** -/
def chartSphereMap (i₁ : CRChart δ fun _ => True) {i : Fin (i₁.X.B.top + 1)} (hX : i₁.X.IsSphereChart i) (hA : i₁.X.AreaNear) {q : Q} (hq : ∀ z ∈ i₁.X.P, (i₁.X.K.type z).lev = none → i₁.X.B.u z ≠ q)
    {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)
    (hF : (hX.chartU hq u1 u2 u3 u4).IsFull) (D' : (hX.chartU hq u1 u2 u3 u4).CRData) : SphereMap q i₁ ⟨hX.chartU hq u1 u2 u3 u4, hF, trivial, D'⟩ where
  dom := hX.rep q ⁻¹' U ∩ interior {p | ∀ hp : p ∈ i₁.X.O, SameAreas (i₁.X.𝓕.agrees_parO p) H i₁.X.B.u (glued p hp).data.u}
  isOpen_dom := (u1.preimage (hX.continuous_rep q)).inter isOpen_interior
  center_dom := ⟨u2, mem_interior_iff_mem_nhds.2 hA⟩
  m := hX.rep q
  smooth := hX.isScSmooth_rep_chartU hq u1 u2 u3 u4
  center := rfl
  maps _ hp hd := hX.rep_mem_chartU hq u1 u2 u3 u4 hp hd.1
  A := hX.cutOp
  C := i₁.X.sph
  e := id
  continuous_e := continuous_id
  surjective_e := surjective_id
  nodes _ h := h
  discs _ := rfl
  disj _ h := hX.discs_disj h
  dom_iff _ _ _ _ := Iff.rfl
  sphere _ hp hd _ _ h := hX.sphere_pr hp (hX.sphereSet_glued hp (interior_subset hd.2 hp)) h
  glue p hp hd h := hX.exists_glue hq u1 u2 u3 u4 i₁.D.toFormData D'.toFormData hp (hX.rep_mem_chartU hq u1 u2 u3 u4 hp hd.1) (hX.sphereSet_glued hp (interior_subset hd.2 hp)) h

/-! ## 2. The class over the set `viaU q 𝒰` -/

variable {R : CRRep δ}

set_option maxHeartbeats 1000000 in
/-- **The multisection `Λ ∘ r_q` belongs to the class over the set of all `α` with `r_q(α) ∈ 𝒰`**, if `Λ` belongs to the class over `𝒰`. -/
theorem isOver_viaSphere {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) (q : Q) {Λ : FormSpace δ → ℚ≥0} (hΛ : (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ)) :
    (sphereClass R).IsOver (R.over (viaU q 𝒰)) (pullΛ R (viaSphere q Λ)) := by
  have hO := isOpen_viaU h𝒰 q
  refine (sphereClass_isOver_iff hO).2 ⟨⟨isWFunctorOn_pullΛ R _ _, fun x hx => ?_⟩, fun α hα h e he => ?_⟩
  · obtain ⟨T₀⟩ := ChartTriv.nonempty R x
    have h0 := buildingClass_bld T₀ T₀.mem
    have hα : buildingClass δ (T₀.bld x) ∈ viaU q 𝒰 := h0 ▸ hx
    have hm : (T₀.bld x).IsMarked := mem_markedSet.1 hα.1
    obtain ⟨T, t1, hN, hA, -, i, -, b2, -, -, b5, b6⟩ := exists_triv_sphere_at_off R (fun P => ⟨_, P.1.reps_nonempty.some_mem⟩) x (T₀.rep T₀.mem) hm (finite_singleton q)
    obtain ⟨e₁⟩ : Nonempty (Building.Iso (T.bld x) (T₀.bld x)) := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans h0.symm)
    obtain ⟨e₂⟩ : Nonempty (Building.Iso (bld T.i.X.hB) (T.bld x)) := by
      obtain ⟨f, -⟩ := T.i.X.exists_isoCenter
      have key : ∀ c : T.i.X.Space, c = T.i.X.centerPt → Nonempty (Building.Iso (bld T.i.X.hB) (T.i.X.glued c.down.1 c.down.2)) := fun c hc => by subst hc; exact ⟨f⟩
      exact key _ t1
    let e := e₂.trans e₁
    have hX := ChartData.isSphereChart_of hm hN e (b2 e) (b5 e)
    have hq : ∀ z ∈ T.i.X.P, (T.i.X.K.type z).lev = none → T.i.X.B.u z ≠ q := b6
    obtain ⟨W, hW, w1⟩ := holdsForSmall_crData (hX.chart q hq)
    obtain ⟨U, u1, u2, u3, u4, u5, -, hF⟩ := (hX.chart q hq).exists_isFull hW
    obtain ⟨D'⟩ := w1 U u1 u2 u3 u4 u5
    let P := chartSphereMap T.i hX hA hq u1 u2 u3 u4 hF D'
    obtain ⟨x', T₁, hR, -⟩ := exists_triv_center (a := R) (bld (hX.chartU hq u1 u2 u3 u4).hB)
    obtain ⟨t⟩ := exists_trivAt (i := ⟨hX.chartU hq u1 u2 u3 u4, hF, trivial, D'⟩) hR (Building.Iso.refl _)
    have hx' : R.g x' ∈ 𝒰 := by
      have hm' : (T.i.X.glued T.i.X.center T.i.X.center_mem).IsMarked := by
        obtain ⟨f, -⟩ := T.i.X.exists_isoCenter
        exact hX.marked.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
      obtain ⟨f, -, -⟩ := P.glue T.i.X.center T.i.X.center_mem P.center_dom hm'
      have k1 : ∀ (j : CRChart δ fun _ => True) (c : j.X.Space), c = j.X.centerPt → buildingClass δ (j.X.glued c.down.1 c.down.2) = buildingClass δ (j.X.glued j.X.center j.X.center_mem) := fun j c hc => by subst hc; rfl
      have k2 : R.g x' = buildingClass δ ((hX.chartU hq u1 u2 u3 u4).glued _ (hX.chartU hq u1 u2 u3 u4).center_mem) := (buildingClass_bld t.toTriv t.mem).symm.trans (k1 _ _ t.center)
      have k3 : R.g x = buildingClass δ (T.i.X.glued T.i.X.center T.i.X.center_mem) := (buildingClass_bld T T.mem).symm.trans (k1 _ _ t1)
      have k4 : setSphereClass (R.g x) q ∈ 𝒰 := hx.2
      rw [k3, setSphereClass_buildingClass hm'] at k4
      rw [k2]
      exact (buildingClass_eq.2 ⟨f⟩ : buildingClass δ ((T.i.X.glued T.i.X.center T.i.X.center_mem).setSphere hm' q) = _) ▸ k4
    refine SphereMap.ebClass_mem (T := T) (T' := t.toTriv) P t1 t.center (hΛ.2 x' hx') (R.isOpen_over (isClopen_markedSet (δ := δ)).isOpen) (show R.g x ∈ markedSet δ from hx.1) fun y hy hyV => mem_markedSet.1 ?_
    rw [buildingClass_bld T hyV]; exact hy
  · by_contra h3
    rw [viaSphere_formClass h e, if_neg h3] at he
    exact lt_irrefl _ he

end SFT
