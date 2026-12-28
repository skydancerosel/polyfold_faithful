import SFT.Compactness.FloorForms
import SFT.Compactness.SphereRemoval

/-!
# Discs at the marked points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4, 4.5 and 10.2.  The complex structures on the surfaces converge near the marked points, and after a change of the presentation by diffeomorphisms which converge to the identity they are constant there.  So the necks and the punctured
discs are treated in the same way.  The statements and the proofs are ours.

* `IsAdjusted`: a presentation which differs from another one by such diffeomorphisms.
* **`exists_markedDiscs`**: the surfaces `Y_n`, for large `n`, have a presentation on the same surface `X` with discs at the marked points on which the structures do not vary.
* **`LimitData.exists_markedDiscs`**: limit data for the old presentation are limit data for the new one, with the same shifts and the same limit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-- **The presentation `P` of the surfaces `Y_{n+N}` is the presentation `D`, changed by `f_n`**: `P.toY n = D.toY (n + N) ∘ f_n`, where `f_n` converges to the identity, preserves the components, and is the identity at the special points; the same nodes are resolved, and the necks of `P` lie in those of `D`. -/
structure IsAdjusted (D : GluedSeq Y) (N : ℕ) (P : GluedPresentation D.X fun n => Y (n + N)) (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞) : Prop where
  toY : ∀ n, ∀ q ∈ P.𝒟.dom (P.c n), f n q ∈ D.𝒟.dom (D.c (n + N)) ∧ P.toY n q = D.toY (n + N) (f n q)
  par : ∀ n x, (P.c n).at' x = 0 ↔ (D.c (n + N)).at' x = 0
  conv : ∀ q, SmoothConvAt E2 E2 atTop (fun n => f n) (fun q => q) q
  comp : ∀ n q, f n q ∈ connectedComponent q
  special : ∀ n, ∀ q ∈ D.X.special, f n q = q
  neck : ∀ (x : nodalPts D.X) n ρ, 0 < ρ → ρ ≤ 1 → neckImage P.toGluedSeq x.1 (P.𝒟.chart x) n ρ ⊆ neckImage D x.1 (D.𝒟.chart x) (n + N) ρ

/-- **Discs at the marked points** on which the structures do not vary, [BEHWZ], 4.4 and 4.5: after a shift of the index there is such a presentation on the same surface. -/
theorem exists_markedDiscs (D : GluedSeq Y) : ∃ (N : ℕ) (P : GluedPresentation D.X fun n => Y (n + N)) (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ), MarkedDiscs P.toGluedSeq χ ∧ IsAdjusted D N P f := by
  classical
  have : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  set A : Finset D.X.S := Finset.univ.image D.X.marked with hAdef
  have hmA : ∀ i, D.X.marked i ∈ A := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hA : ∀ p ∈ A, p ∉ nodalPts D.X := fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact GWMemoir.General.marked_not_mem_nodalPts i
  obtain ⟨l, hl⟩ := exists_shrink D.𝒟 A hA
  set C : Set D.X.S := (shrinkDisks D.𝒟 l).union with hCdef
  have hC : IsClosed C := SmallDiskStructure.isClosed_union
  obtain ⟨f, k₁, f1, f2, f3, f4, ⟨U₀, hU₀, hAU, f5⟩, f6⟩ := exists_freeze_fix D.k_lim A hC hl
  have hpar : ∀ᶠ n in atTop, ∀ x, l.1 ^ 2 * ‖(D.c n).at' x‖ < 1 := eventually_all.2 fun x => by
    have h1 : Tendsto (fun n => l.1 ^ 2 * ‖(D.c n).at' x‖) atTop (𝓝 0) := by
      simpa using ((D.c_lim x).norm.const_mul (l.1 ^ 2))
    exact h1.eventually_lt_const one_pos
  have hcomp : ∀ᶠ n in atTop, ∀ q, f n q ∈ connectedComponent q := by
    have h1 : ∀ q ∈ (univ : Set D.X.S), ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 q, f z.1 z.2 ∈ connectedComponent z.2 := fun q _ => by
      have h2 := (p1ut_isOpen_comp D.X q).mem_nhds mem_connectedComponent
      filter_upwards [(f2 q).tendsto.eventually h2, tendsto_snd.eventually h2] with z e1 e2
      rw [← connectedComponent_eq e2]; exact e1
    have h3 : ∀ᶠ n in atTop, ∀ q ∈ (univ : Set D.X.S), f n q ∈ connectedComponent q := by
      refine isCompact_univ.induction_on (p := fun S => ∀ᶠ n in atTop, ∀ q ∈ S, f n q ∈ connectedComponent q) (Eventually.of_forall fun _ _ h => h.elim) (fun _ _ hst h => h.mono fun _ h q hq => h q (hst hq))
        (fun _ _ h h' => (h.and h').mono fun _ h q hq => hq.elim (h.1 q) (h.2 q)) fun q hq => ?_
      obtain ⟨u, hu, V, hV, huV⟩ := eventually_prod_iff.1 (h1 q hq)
      exact ⟨{y | V y}, nhdsWithin_le_nhds hV, hu.mono fun n hn y hy => huV hn hy⟩
    exact h3.mono fun n h q => h q (mem_univ q)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpar.and (f5.and (f6.and hcomp)))
  have hN' := fun n => hN (n + N) (Nat.le_add_left N n)
  have hsh := strictMono_shift N
  set D₁ : GluedSeq fun n => Y (n + N) := (D.comp hsh).shrink l fun n => (hN' n).1 with hD₁
  have e1 : ∀ n, ∀ q ∈ (shrinkDisks D.𝒟 l).union, f (n + N) =ᶠ[𝓝 q] fun q => q := fun n q hq => f1 _ q hq
  have e2 : ∀ n i, f (n + N) (D.X.marked i) = D.X.marked i := fun n i => (hN' n).2.2.1 _ (hmA i)
  have e3 : Tendsto (fun n => k₁ (n + N)) atTop (𝓝 D.X.j) := f4.comp hsh.tendsto_atTop
  -- the discs
  obtain ⟨T, hT, hTd⟩ := A.finite_toSet.t2_separation
  have hch : ∀ i, ∃ φ : OpenPartialHomeomorph D.X.S ℂ, HolChart D.X.j φ ∧ D.X.marked i ∈ φ.source ∧ φ (D.X.marked i) = 0 ∧ closedBall 0 1 ⊆ φ.target ∧ φ.source ⊆ U₀ ∩ Cᶜ ∩ T (D.X.marked i) := fun i =>
    exists_unit_chart (k := D.X.j) _ (((hU₀.inter hC.isOpen_compl).inter (hT _).2).mem_nhds ⟨⟨hAU _ (hmA i), hl _ (hmA i)⟩, (hT _).1⟩)
  choose Ψ a1 a2 a3 a4 a5 using hch
  have hΨs : ∀ i, (Ψ i).symm '' closedBall 0 1 ⊆ U₀ ∩ Cᶜ ∩ T (D.X.marked i) := by
    rintro i _ ⟨z, hz, rfl⟩
    exact a5 i ((Ψ i).map_target (a4 i hz))
  set D₂ := D₁.adjust (fun n => f (n + N)) (fun n => k₁ (n + N)) e1 e2 (fun n => f3 _) e3 with hD₂
  let P : GluedPresentation D.X fun n => Y (n + N) := ⟨D₂.𝒟, D₂.c, D₂.k, D₂.agrees, D₂.iso, D₂.c_lim, D₂.k_lim⟩
  have hpr : ∀ n x, (P.c n).at' x = (l.1 : ℂ) ^ 2 * (D.c (n + N)).at' x := fun n x => rfl
  have hto : ∀ n, ∀ q ∈ P.𝒟.dom (P.c n), f (n + N) q ∈ D.𝒟.dom (D.c (n + N)) ∧ P.toY n q = D.toY (n + N) (f (n + N) q) := fun n q hq => by
    have b0 := carries_of_id (𝒟 := shrinkDisks D.𝒟 l) (c := shrinkPar l (D.c (n + N)) (hN' n).1) (f := f (n + N)) fun q hq => (e1 n q hq).eq_of_nhds
    have b2 : f (n + N) q ∈ (shrinkDisks D.𝒟 l).dom (shrinkPar l (D.c (n + N)) (hN' n).1) := (b0.1 q).2 hq
    refine ⟨shrink_dom_subset (hN' n).1 b2, ?_⟩
    have b3 : D₂.toY n q = D₁.toY n (f (n + N) q) := congrArg (fun p => (D₁.iso n).φ p) (b0.diffeo_proj hq)
    have b4 : D₁.toY n (f (n + N) q) = D.toY (n + N) (f (n + N) q) := congrArg (fun p => (D.iso (n + N)).φ p) (shrinkIso_proj (hN' n).1 (D.agrees (n + N)) b2)
    exact b3.trans b4
  refine ⟨N, P, fun n => f (n + N), Ψ, ⟨fun i => ?_, fun i i' hi => ?_, fun i n q hq => (hN' n).2.1 q (hΨs i hq).1.1⟩, hto, fun n x => ?_, fun q => (f2 q).comp_index hsh.tendsto_atTop, fun n => (hN' n).2.2.2, fun n q hq => ?_, fun x n ρ hρ hρ1 => ?_⟩
  · refine ⟨⟨(a1 i).smooth, (a1 i).smooth_symm, (a1 i).holo⟩, a2 i, a3 i, a4 i, fun y hy => absurd (hy ▸ y.2) (hA _ (hmA i)),
      fun y _ => disjoint_left.2 fun q hq hq' => (hΨs i hq').1.2 (SmallDiskStructure.mem_union.2 ⟨y, hq⟩), fun i' hi hq => ?_⟩
    exact disjoint_left.1 (hTd (hmA i') (hmA i) hi) (hT _).1 (hΨs i hq).2
  · exact (hTd (hmA i) (hmA i') fun h => hi (D.X.marked.injective h)).mono (fun _ h => (hΨs i h).2) fun _ h => (hΨs i' h).2
  · rw [hpr, mul_eq_zero]; exact or_iff_right (pow_ne_zero 2 l.ne_zero)
  · rcases hq with ⟨i, rfl⟩ | h
    · exact e2 n i
    · exact (e1 n q (SmallDiskStructure.mem_union.2 ⟨⟨q, h⟩, SmallDiskStructure.self_mem_cdisk (𝒟 := shrinkDisks D.𝒟 l) _ zero_le_one⟩)).eq_of_nhds
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ annulus (‖(P.c n).at' x‖ / ρ) ρ := (annulus_node P.toGluedSeq x n ρ).subset hz
    have c1 : ‖z‖ < 1 := hz'.2.trans_le hρ1
    have c2 : ‖(P.c n).at' x‖ < ‖z‖ := (le_div_self (norm_nonneg _) hρ hρ1).trans_lt hz'.1
    have c3 : (P.𝒟.chart x).symm z ∈ P.𝒟.dom (P.c n) := SmallDiskStructure.pt_mem_dom c2 c1.le
    have c4 : (P.𝒟.chart x).symm z = (D.𝒟.chart x).symm (z / l.1) := scl_symm _
    have c5 : f (n + N) ((P.𝒟.chart x).symm z) = (P.𝒟.chart x).symm z := (e1 n _ (SmallDiskStructure.mem_union.2 ⟨x, SmallDiskStructure.pt_mem_cdisk c1.le c1.le⟩)).eq_of_nhds
    have hl1 : (2 : ℝ) ≤ l.1 := l.2
    have hl0 := l.pos
    have c6 : ‖z / (l.1 : ℂ)‖ = ‖z‖ / l.1 := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl0.le]
    refine ⟨z / l.1, (annulus_node D x (n + N) ρ).superset ⟨?_, ?_⟩, ?_⟩
    · have c7 := hz'.1
      rw [hpr, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl0.le, div_lt_iff₀ hρ] at c7
      rw [c6, div_lt_div_iff₀ hρ hl0]
      have c8 := norm_nonneg ((D.c (n + N)).at' x)
      nlinarith [mul_nonneg c8 hl0.le]
    · rw [c6]
      exact (div_le_self (norm_nonneg _) (by linarith)).trans_lt hz'.2
    · change D.toY (n + N) ((D.𝒟.chart x).symm (z / l.1)) = P.toY n ((P.𝒟.chart x).symm z)
      rw [(hto n _ c3).2, c5, c4]

/-! ## 2. Limit data -/

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [∀ n, MeasurableSpace (Y n).S]
  {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S}

/-- **Limit data for the changed presentation**, with the same shifts and the same limit. -/
theorem LimitData.of_adjusted {D : GluedSeq Y} {N : ℕ} {P : GluedPresentation D.X fun n => Y (n + N)} {f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞} (hP : IsAdjusted D N P f) {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) : LimitData (E := E) P.toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n => σ (n + N)) a₀ u₀ := by
  have hsh := (strictMono_shift N).tendsto_atTop
  have hev : ∀ p, p ∉ nodalPts D.X → ∀ᶠ z : ℕ × D.X.S in atTop ×ˢ 𝓝 p, P.toY z.1 z.2 = D.toY (z.1 + N) (f z.1 z.2) := fun p hp => by
    filter_upwards [P.eventually_mem_dom hp] with z hz using (hP.toY z.1 z.2 hz).2
  refine ⟨fun n => h.shift _, fun p h1 h2 => ?_, fun p h1 h2 => ?_, ⟨fun x => ?_, fun i χ hχ => ?_⟩⟩
  · have h3 := SmoothConvAt.comp (f := fun n => (f n : D.X.S → D.X.S)) (g := fun q => q) (f₂ := fun n q => a (n + N) (D.toY (n + N) q) - σ (n + N) q) ((h.conv_a p h1 h2).comp_index hsh) (hP.conv p)
    refine h3.congr ?_ .rfl
    filter_upwards [hev p h1] with z hz
    have h4 : σ (z.1 + N) (f z.1 z.2) = σ (z.1 + N) z.2 := (h.shift _).apply_eq_of_isPreconnected isPreconnected_connectedComponent (hP.comp z.1 z.2) mem_connectedComponent
    change a (z.1 + N) (P.toY z.1 z.2) - σ (z.1 + N) z.2 = _
    rw [hz, ← h4]
  · have h3 := SmoothConvAt.comp (f := fun n => (f n : D.X.S → D.X.S)) (g := fun q => q) (f₂ := fun n q => u (n + N) (D.toY (n + N) q)) ((h.conv_u p h1 h2).comp_index hsh) (hP.conv p)
    refine h3.congr ?_ .rfl
    filter_upwards [hev p h1] with z hz
    exact congrArg (u (z.1 + N)) hz
  · have h3 := (h.necks.node x).comp hsh
    exact NoLossAt.of_subset (D := D.comp (strictMono_shift N)) (D' := P.toGluedSeq) (φ := D.𝒟.chart x) h3 fun n ρ hρ hρ1 => hP.neck x n ρ hρ hρ1
  · obtain ⟨φ, hφ⟩ := exists_attachDisk_marked D.𝒟 i
    have h3 : NoLossAt (D.comp (strictMono_shift N)) (fun n => ν (n + N)) (D.X.marked i) φ := (h.necks.marked i φ hφ).comp hsh
    refine h3.of_transfer (D := D.comp (strictMono_shift N)) (D' := P.toGluedSeq) hφ hχ (GWMemoir.General.marked_not_mem_nodalPts (X := D.X) i) (fun n => hν _) (F := fun z => f z.1 z.2) (hP.conv _).tendsto ?_
    exact (hev _ (GWMemoir.General.marked_not_mem_nodalPts i)).mono fun z hz => hz.symm

/-- **Limit data with discs at the marked points**, [BEHWZ], 10.2. -/
theorem LimitData.exists_markedDiscs {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) (hν : ∀ n y, ν n {y} = 0) :
    ∃ (N : ℕ) (P : GluedPresentation D.X fun n => Y (n + N)) (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ), MarkedDiscs P.toGluedSeq χ ∧ IsAdjusted D N P f ∧
      LimitData (E := E) P.toGluedSeq (fun n => a (n + N)) (fun n => u (n + N)) (fun n => ν (n + N)) (fun n => σ (n + N)) a₀ u₀ := by
  obtain ⟨N, P, f, χ, h1, h2⟩ := SFT.Compactness.exists_markedDiscs D
  exact ⟨N, P, f, χ, h1, h2, h.of_adjusted h2 hν⟩

end SFT.Compactness
