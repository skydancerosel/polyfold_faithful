import SFT.Orientation.NeckBuildingFamily
import SFT.Orientation.NeckGluedApply
import SFT.Orientation.NeckAvgCplx
import SFT.Orientation.TotPath

/-!
# The glued orientation near the centre of a chart

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, §5.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`X` is a chart at a building, with the interface pairs and the nodes inside the floors as pairs of punctures. For small `r > 0` and `a > 0` all pairs are glued, and the building at `P(r, a, v₀)` is a surface with necks.

* `exists_wide`: the necks are disjoint, if they are long.
* `exists_neckMatrix`: there are cut-off functions for the necks; with `exists_isAverage_cplx` there are all data on which the gluing maps depend.
* `GluedMaps.toGlued`: the family `Glued` of a family of glued maps.
* `exists_good_centre`: a stabilization of the operator at the centre by forms and evaluations off the necks.
* **`exists_glued_chart`**: an orientation of the operator at the centre, with the constants at the pairs, and the glued orientation at `P(r, a, v₀)` have the same reading by stabilizations off the necks, for all small `(r, a)`.
* `exists_glued_chart_op`: the same for the operators of the glued surfaces themselves, with all data chosen; `exists_necks_chart_ellipsoid`: a building of height two over an ellipsoid with `M > 0` necks.

The set of pairs may be empty.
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

/-! ## 1. Long necks are disjoint, and the cut-off functions -/

section Wide

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)}

/-- **Long necks are disjoint**, and no other puncture is in their closure. -/
theorem exists_wide (hinj : ∀ b i b' i', (Φ b i).x = (Φ b' i').x → (b, i) = (b', i')) : ∃ R₀ : ℝ, ∀ {X' : NodedSurface} {W' : EndSystem X'} {B' : W'.EndBundle F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {R : Fin n → ℝ} (N : NeckSurf a Φ J R), (∀ i, R₀ ≤ R i) → N.Wide := by
  classical
  have h1 : (range (fun q : Bool × Fin n => (Φ q.1 q.2).x) ∪ W.Γ).Finite := (finite_range _).union (W.finite_pts.subset subset_union_left)
  obtain ⟨U, hU, hd⟩ := h1.t2_separation
  have h2 : ∀ b i, ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → cap (Φ b i) r ⊆ U (Φ b i).x := fun b i => (Φ b i).exists_cap_subset ((hU _).2.mem_nhds (hU _).1)
  choose r₀ hr using h2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ b i, r₀ b i ≤ M := by
    obtain ⟨M, hM⟩ := (finite_range fun q : Bool × Fin n => r₀ q.1 q.2).bddAbove
    exact ⟨M, fun b i => hM ⟨(b, i), rfl⟩⟩
  refine ⟨M + 7, fun {X' W' B' A' a R} N hR => ⟨fun b i b' i' h => ?_, fun c i y hy hc => ?_⟩⟩
  · exact (hd (Or.inl ⟨(b, i), rfl⟩) (Or.inl ⟨(b', i'), rfl⟩) fun e => h (hinj _ _ _ _ e)).mono (hr b i _ (by linarith [hM b i, hR i])) (hr b' i' _ (by linarith [hM b' i', hR i']))
  · by_contra hne
    have h3 := (hd (Or.inr hy) (Or.inl ⟨(c, i), rfl⟩) hne).closure_right (hU y).2
    exact disjoint_left.1 h3 (hU y).1 (closure_mono (hr c i _ (by linarith [hM c i, hR i])) hc)

/-- **There are cut-off functions for the necks.** -/
theorem exists_neckMatrix : ∃ ρ θ : ℝ → ℝ, NeckMatrix ρ θ := by
  let g : ℝ → ℝ := fun s => Real.smoothTransition ((s + 1) / 2)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  obtain ⟨ρ, θ, h, -, -⟩ := NeckMatrix.exists_of (c := fun s => 1 - g s) (e₂ := g) (contDiff_const.sub hg) hg (fun s => sub_nonneg.2 (Real.smoothTransition.le_one _)) (fun s => Real.smoothTransition.nonneg _) (fun s => by simp)
    (fun s hs => by have : g s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith); simp [this])
    (fun s hs => by have : g s = 1 := Real.smoothTransition.one_of_one_le (by linarith); simp [this])
  exact ⟨ρ, θ, h⟩

end Wide

/-! ## 2. The family of a chart -/

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}
  {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {M : ℕ} (e : Fin M ≃ Pr X.B) (T : ∀ j, PairFrameAt 𝒜 h j) (m : ℕ)

/-- The frames at the pairs, numbered by `e`. -/
theorem framePairs_nbF : FramePairs (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T true) (nbF e T false) m (fun _ => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S.1) (fun i => (endSystem δ X.hB).free.w m (pairPt (e i, false))) :=
  have H := framePairs_neck T m
  { mem₁ := fun i => H.mem₁ (e i), mem₂ := fun i => H.mem₂ (e i), nhd₁ := fun i => H.nhd₁ (e i), nhd₂ := fun i => H.nhd₂ (e i), inj₁ := H.inj₁.comp e.injective, inj₂ := H.inj₂.comp e.injective, J₁ := fun i => H.J₁ (e i), J₂ := fun i => H.J₂ (e i),
    S₁ := fun i => H.S₁ (e i), S₂ := fun i => H.S₂ (e i), δ₁ := fun i => H.δ₁ (e i), δ₂ := fun i => H.δ₂ (e i), symm := fun i => H.symm (e i), smooth := fun i => H.smooth (e i), pos := fun i => H.pos (e i), gap := fun i => H.gap (e i) }

theorem weight_nbF (b : Bool) (i : Fin M) : (endSystem δ X.hB).free.w m (nbF e T b i).x = (endSystem δ X.hB).free.w m (pairPt (e i, false)) := by
  cases b
  exacts [(framePairs_nbF e T m).δ₂ i, (framePairs_nbF e T m).δ₁ i]

theorem nbF_ne (i i' : Fin M) : (nbF e T true i).x ≠ (nbF e T false i').x := fun h => by
  have h1 : (T (e i)).Φ₁.x = (T (e i')).Φ₂.x := h
  rw [(T (e i)).at₁, (T (e i')).at₂] at h1
  exact Bool.noConfusion (congrArg Prod.snd (pairPt_injective X.hB h1))

/-- The operator at the centre, on the sections which vanish at all punctures and nodal points, has frames at them. -/
theorem hasFrame_centre (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) : ∀ x ∈ (endSystem δ X.hB).free.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) U :=
  (isAsymptotic_free 𝒜 h (IsBuilding.hasOrbitEnds hB _)).exists_frame (isMatched_mapBundle 𝒜 h.free) (isZeroOrder_mapTerm 𝒜 h.free)

/-- The operator of a map with ends at periodic orbits has frames at all points of the ends. -/
theorem hasFrame_glued (𝒜 : Ambient J (emC X.L)) {Y : NodedSurface} {W : EndSystem Y} {a : Y.S → ℝ} {u : Y.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h) (mapTerm 𝒜 a u) U :=
  (isAsymptotic_mapBundle 𝒜 h ho).exists_frame (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h)

/-- The ends of the map of `S` are asymptotic to periodic orbits. -/
def MapOn.Orb (S : MapOn X) : Prop := HasOrbitEnds S.2.1 J S.2.2.1 S.2.2.2

theorem GluedMaps.orb {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} {κ : Type} (𝒢 : GluedMaps hk κ) {t : κ} {p : X.Sp 0} {hp : p ∈ X.O} (h1 : 𝒢.mapOn t = chartMap hp) (hl : ∀ m, (glued p hp).IsLevel δ m) : HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t) := by
  have h2 : (𝒢.mapOn t).Orb := by rw [h1]; exact Building.hasOrbitEnds hl
  exact h2

/-- The restriction of the family to other parameters. -/
theorem SmallNecks.comp {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {κ κ' : Type*} {l : Filter κ} {l' : Filter κ'} {X' : κ → NodedSurface} {W' : ∀ t, EndSystem (X' t)} {B' : ∀ t, (W' t).EndBundle F} {A' : ∀ t, (X' t).S → F →L[ℝ] E2 →L[ℝ] F} {a : ∀ t, SurfLoc B (B' t) A (A' t)} {R : κ → Fin n → ℝ}
    {N : ∀ t, NeckSurf (a t) Φ J (R t)} {S : ∀ i, SmLoop (V i)} {δ : Fin n → ℝ} {k : ℕ} (h : SmallNecks l N S δ k) {φ : κ' → κ} (hφ : Tendsto φ l' l) : SmallNecks l' (fun t => N (φ t)) S δ k := fun i ε hε => hφ.eventually (h i ε hε)

section Main

variable {e T m} {ℓ : ℕ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hℓ : 2 ≤ ℓ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
  {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) ((fun i => ((framePairs_nbF e T m).pos i).le) i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1} {c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)}
  {hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j} {κ : Type}

/-- **The family `Glued` of a family of glued maps**, its necks and its gluing maps. -/
def GluedMaps.toGlued (𝒢 : GluedMaps hk κ) (ho : ∀ t, HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t))
    (al : ∀ t, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R e t))
    (β : κ → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (hβ : ∀ t, (N t).IsCst (isMatched_mapBundle 𝒜 h.free) hℓ (β t))
    (T₁ : ∀ t, (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 (𝒢.smooth t)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti (fun _ => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) (ℓ + m + 1) (fun i => ((framePairs_nbF e T m).pos i).le))
    (T₂ : ∀ t, (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 (𝒢.smooth t)).sp ℓ hℓ) m) × AntiF (fun _ => SumV (GWMemoir.StdE (n - 1))) (ℓ + m) (fun i => ((framePairs_nbF e T m).pos i).le))
    (h₁ : ∀ t, (N t).GlueS (fun i => ((framePairs_nbF e T m).pos i).le) (isMatched_mapBundle 𝒜 h.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (weight_nbF e T m) hM lam (β t) (T₁ t)) (h₂ : ∀ t, (N t).GlueF (fun i => ((framePairs_nbF e T m).pos i).le) hℓ (weight_nbF e T m) hM (T₂ t))
    (nr : ∀ t, Near (T₁ t) (T₂ t) (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))
      (prodOp (crF m (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (isZeroOrder_mapTerm 𝒜 (𝒢.smooth t)) (hasFrame_glued 𝒜 (𝒢.smooth t) (ho t))) (antiAll (hδ := (fun i => ((framePairs_nbF e T m).pos i).le)) (S := fun i => (T (e i)).S) (framePairs_nbF e T m).pos (framePairs_nbF e T m).gap (ℓ + m)))) :
    Glued (S := fun i => (T (e i)).S) (framePairs_nbF e T m) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (isMatched_mapBundle 𝒜 h.free) hℓ (weight_nbF e T m) hM lam c₀ κ :=
  ⟨_, 𝒢.W', fun t => mapBundle 𝒜 (𝒢.smooth t), fun t => mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t), al, 𝒢.R e, N, _, _, _, β, hβ, T₁, T₂, h₁, h₂, nr⟩

/-- `𝒟` is the family `Glued` made of `𝒢`: the surfaces, their ends, bundles and operators are those of `𝒢`, and off the necks the comparison with the surface of the centre is the projection. -/
def GluedMaps.IsGlued (𝒢 : GluedMaps hk κ) (𝒟 : Glued (S := fun i => (T (e i)).S) (framePairs_nbF e T m) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (isMatched_mapBundle 𝒜 h.free) hℓ (weight_nbF e T m) hM lam c₀ κ) : Prop :=
  ∃ ho al N β hβ T₁ T₂ h₁ h₂ nr, 𝒟 = 𝒢.toGlued hB hℓ ho al N β hβ T₁ T₂ h₁ h₂ nr ∧ ∀ t, (al t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒢.R e t) ∧ ∀ y, (al t).τ.symm y = 𝒢.pr t y

/-- **A stabilization at the centre off the necks**: for all columns `c₀` and all values `b₀` of the constants with the values at the ends as in `exists_glued_chart` there are finitely many forms, zero near the punctures of the pairs, and finitely many evaluations off them, which make the operator at the centre bijective. -/
theorem exists_good_centre (c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)) (b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) {R₀ : ℝ}
    (hb : ∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e T b i).φ.target → b₀ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) k = (nbF e T b i).Λ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) ((k i).1 (tt b p.2 : S¹))) :
    ∃ (n₁ n₂ : ℕ) (𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) (Fin n₁ → ℝ) (Fin n₂ → ℝ)) (r₀ : ℝ) (y : Fin n₂ → (NodedSurface.sigma X.Y).S) (f : Fin n₂ → ℝ × (Fin X.N → ℝ) →L[ℝ] ℝ),
      𝒮.Good (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB))) ∧ (∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev hℓ m z (𝒮.c x) = 0) ∧
      (∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀) ∧ ∀ k ξ j, 𝒮.π (k, ξ) j = f j (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k) :=
  have H := framePairs_nbF e T m
  exists_stab_offNecks (S := fun i => (T (e i)).S) (fun b i => by cases b; exacts [H.mem₂ i, H.mem₁ i]) (fun b i => by cases b; exacts [H.nhd₂ i, H.nhd₁ i]) _ b₀ ⟨R₀ - 6, fun k i p hp ht => hb k true i p hp ht⟩

end Main

set_option maxHeartbeats 1600000 in
-- the statement contains the spaces of sections and forms of a chart with all their instances, and they are unfolded several times
/-- **The glued orientation near the centre of a chart.** There are fitted frames at all pairs, with any choice `μ₀` of the coordinates at the interface pairs. For all cut-off functions `(ρ, θ)` and averages `lam` there are constants `b₀` with columns `c₀`, and a family `𝒢` with parameters `w`, all small positive `(r, a)`, each once, whose surfaces are those of the chart at `P(r, a, v₀)`; it is a family of surfaces with necks `𝒟`. Let `𝒮` be good at `T₀ = c₀ + D`, by forms which vanish near the punctures of the pairs and by finite sums of evaluations off them. Let `Q'` be compact perturbations of the operators `D_t` of the glued surfaces with `‖Q'_t - D_t‖ → 0`, read on the surface of the centre, and `𝒮'` stabilizations which tend to `𝒮`. Then for small `(r, a)` the stabilization `𝒮'` is good at `Q'`, and the glued orientation has the reading by `𝒮'` which `o` has by `𝒮`. -/
theorem exists_glued_chart [CompactSpace Q] [Nonempty (NodedSurface.sigma X.Y).S] (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (μ₀ : Marking X) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {M : ℕ} (e : Fin M ≃ Pr X.B) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ (T : ∀ j, PairFrameAt 𝒜 h j) (_ : ∀ j, IsFitted 𝒜 h (T j)) (_ : IsMarked μ₀ T), ∀ {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) ((fun i => ((framePairs_nbF e T m).pos i).le) i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1} {μ : Fin M → (ℝ → ℝ) → ℝ}
      (_ : ∀ i, IsAverage (b := Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (T (e i)).S.2.2 (lam i) (μ i)),
      ∃ (b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) (c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)) (R₀ : ℝ),
        (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e T b i).φ.target → b₀ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) k = (nbF e T b i).Λ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) ((k i).1 (tt b p.2 : S¹))) ∧
        (∀ k y, (mapBundle 𝒜 h.free).ev hℓ m y (c₀ k) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => b₀ z k) y) ∧
        (∀ k, ∀ y ∉ (endSystem δ X.hB).free.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h.free).P y (b₀ y k) = b₀ y k) ∧
        (∀ x ∈ (endSystem δ X.hB).free.pts, (∀ b i, x ≠ (nbF e T b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
        ∃ (κ : Type) (w : κ → GlPar X) (𝒢 : GluedMaps (agrees_cen X) κ) (𝒟 : Glued (S := fun i => (T (e i)).S) (framePairs_nbF e T m) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (isMatched_mapBundle 𝒜 h.free) hℓ (weight_nbF e T m) hM lam c₀ κ),
          Injective w ∧ (∀ᶠ v in 𝓝 (0 : GlPar X), v.Pos → v ∈ range w) ∧ (comap w (𝓝 0)).NeBot ∧ (∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t) ∧ ∃ hp : X.retr.toFun (cenP X (w t)) ∈ X.O, 𝒢.mapOn t = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) ∧ 𝒢.IsGlued hB hℓ 𝒟 ∧
          ∀ {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) A₀ B₀)
            (h𝒮 : 𝒮.Good (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))) {r₀ : ℝ} {P : Type} [Fintype P] {y : P → (NodedSurface.sigma X.Y).S} {f : P → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀}
            (_ : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev hℓ m z (𝒮.c x) = 0) (_ : ∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀)
            (_ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k)),
          ∃ σ, (∀ᶠ t in comap w (𝓝 0), 𝒟.IsShift b₀ σ t) ∧
            ∀ {Q' : ∀ t, FredholmOp ((sec (𝒟.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒟.B' t).sp ℓ hℓ) m)} (k : ∀ t, Cpt (𝒟.D t) (Q' t)) (_ : Tendsto (fun t => ‖𝒟.opX σ t (Q' t) - 𝒟.opX σ t (𝒟.D t)‖) (comap w (𝓝 0)) (𝓝 0))
              {𝒮' : ∀ t, Stab ((sec (𝒟.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒟.B' t).sp ℓ hℓ) m) A₀ B₀} {ζ : κ → A₀ → (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)} (_ : ∀ᶠ t in comap w (𝓝 0), ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev hℓ m z (ζ t x) = 0)
              (_ : ∀ x, Tendsto (fun t => ζ t x) (comap w (𝓝 0)) (𝓝 (𝒮.c x))) (_ : ∀ᶠ t in comap w (𝓝 0), ∀ x, (𝒮' t).c x = (𝒟.T' t (ζ t x)).1) {g : κ → P → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀} (_ : ∀ j, Tendsto (fun t => g t j) (comap w (𝓝 0)) (𝓝 (f j)))
              (_ : ∀ᶠ t in comap w (𝓝 0), ∀ v, (𝒮' t).π v = ∑ j, g t j (sev (𝒟.hB' t) (hℓ.trans (Nat.le_succ ℓ)) m ((𝒟.a t).τ.symm (y j)) v)),
              ∀ᶠ t in comap w (𝓝 0), ∃ h' : (𝒮' t).Good (Q' t), ∀ o, Stab.read h' (tr (k t) (totGlueOr (𝒟.near t) isIso_antiAll o)) = Stab.read h𝒮 o := by
  obtain ⟨T, hT, hj, κ, w, 𝒢, w1, w2, w3, w4, hR, al, N, -, n2, n3⟩ := exists_necks_chart X 𝒜 h μ₀ hB e
  refine ⟨T, hT, hj, fun {ρ θ} hM {lam μ} hl => ?_⟩
  have H := framePairs_nbF e T m
  obtain ⟨b₀, c₀, R₀, b1, b2, bs, bo, K⟩ := exists_glued_sum (S := fun i => (T (e i)).S) (hB := isMatched_mapBundle 𝒜 h.free) (hℓ := hℓ) H (nbF_ne e T) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (weight_nbF e T m) hM hl
  refine ⟨b₀, c₀, R₀, b1, b2, bs, bo, ?_⟩
  obtain ⟨R₁, hW⟩ := exists_wide (Φ := nbF e T) (J := fun _ => sumCS (stdCS (n - 1))) (FramePairs.eq_of_x H (nbF_ne e T))
  -- the parameters with long necks
  let s : Set κ := {t | ∀ i, max R₁ 7 ≤ 𝒢.R e t i}
  have hs : s ∈ comap w (𝓝 0) := eventually_all.2 fun i => (hR i).eventually_ge_atTop _
  have hc : comap (fun t : s => w t) (𝓝 (0 : GlPar X)) = comap (↑) (comap w (𝓝 (0 : GlPar X))) := comap_comap.symm
  have ho : ∀ t : s, HasOrbitEnds (𝒢.W' t) J (𝒢.a' t) (𝒢.u' t) := fun t => let ⟨_, _, _, h1, h2⟩ := w4 t; 𝒢.orb h1 h2
  have G := fun t : s => exists_gluing (S := fun i => (T (e i)).S) (N t) (hW (N t) fun i => (le_max_left _ _).trans (t.2 i)) (fun i => (H.pos i).le) (isMatched_mapBundle 𝒜 h.free) (isMatched_mapBundle 𝒜 (𝒢.smooth t)) hℓ (weight_nbF e T m) hM hl (fun i => (le_max_right _ _).trans (t.2 i))
    (isZeroOrder_mapTerm 𝒜 h.free) (isZeroOrder_mapTerm 𝒜 (𝒢.smooth t)) (fun i => Subtype.ext (H.S₁ i)) (fun i => Subtype.ext (H.S₂ i)) (hasFrame_centre h hB) (hasFrame_glued 𝒜 (𝒢.smooth t) (ho t)) H.pos H.gap
  choose β b T₁ T₂ g1 _ g3 g4 _ _ _ g8 using G
  let 𝒟 := (𝒢.sub fun t : s => t.1).toGlued (c₀ := c₀) hB hℓ ho (fun t => al t) (fun t => N t) β (fun t => (g1 t).isCst) T₁ T₂ g3 g4 fun t => g8 t c₀
  refine ⟨s, fun t => w t, 𝒢.sub fun t : s => t.1, 𝒟, w1.comp Subtype.val_injective, ?_, ?_, fun t => w4 t, ⟨ho, _, _, β, _, T₁, T₂, g3, g4, _, rfl, fun t => n2 t⟩, ?_⟩
  · obtain ⟨V, hV, hVs⟩ := hs
    filter_upwards [w2, hV] with v h4 h5 h6
    obtain ⟨t, rfl⟩ := h4 h6
    exact ⟨⟨t, hVs h5⟩, rfl⟩
  · rw [hc]; exact comap_coe_neBot_of_le_principal (le_principal_iff.2 hs)
  · rw [hc]
    intro A₀ B₀ _ _ _ _ _ _ 𝒮 h𝒮 r₀ P _ y f a1 a2 a3
    exact K 𝒮 h𝒮 a1 a2 a3 𝒟 (fun i => (hR i).comp tendsto_comap) ((n3 m (ℓ + m)).comp tendsto_comap)

/-! ## 3. The data exist -/

set_option maxHeartbeats 1600000 in
-- the statement contains the spaces of sections and forms of a chart with all their instances, and they are unfolded several times
/-- **The glued orientation, for the operators of the glued surfaces.** All data in `exists_glued_chart` exist: cut-off functions, averages, a stabilization at the centre and the stabilizations made of it by the gluing maps. For small `(r, a)` they are good at the operators of the glued surfaces, and the glued orientation has the reading of `o`. -/
theorem exists_glued_chart_op [CompactSpace Q] [Nonempty (NodedSurface.sigma X.Y).S] (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (μ₀ : Marking X) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {M : ℕ} (e : Fin M ≃ Pr X.B) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ (T : ∀ j, PairFrameAt 𝒜 h j) (_ : ∀ j, IsFitted 𝒜 h (T j)) (_ : IsMarked μ₀ T) (ρ θ : ℝ → ℝ) (hM : NeckMatrix ρ θ) (lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) ((fun i => ((framePairs_nbF e T m).pos i).le) i) →L[ℝ] kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1)
      (c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)) (κ : Type) (w : κ → GlPar X) (𝒢 : GluedMaps (agrees_cen X) κ) (𝒟 : Glued (S := fun i => (T (e i)).S) (framePairs_nbF e T m) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (isMatched_mapBundle 𝒜 h.free) hℓ (weight_nbF e T m) hM lam c₀ κ)
      (n₁ n₂ : ℕ) (𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) (Fin n₁ → ℝ) (Fin n₂ → ℝ))
      (h𝒮 : 𝒮.Good (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))) (𝒮' : ∀ t, Stab ((sec (𝒟.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒟.B' t).sp ℓ hℓ) m) (Fin n₁ → ℝ) (Fin n₂ → ℝ)),
      Injective w ∧ (∀ᶠ v in 𝓝 (0 : GlPar X), v.Pos → v ∈ range w) ∧ (comap w (𝓝 0)).NeBot ∧ 𝒢.IsGlued hB hℓ 𝒟 ∧ ∀ᶠ t in comap w (𝓝 0), ∃ h' : (𝒮' t).Good (𝒟.D t), ∀ o, Stab.read h' (totGlueOr (𝒟.near t) isIso_antiAll o) = Stab.read h𝒮 o := by
  obtain ⟨T, hT, hj, D⟩ := exists_glued_chart 𝒜 h μ₀ hB e hℓ m
  obtain ⟨ρ, θ, hM⟩ := exists_neckMatrix
  obtain ⟨b₀, c₀, R₀, b1, -, -, -, κ, w, 𝒢, 𝒟, w1, w2, w3, -, w5, K⟩ := D hM fun i => isAverage_avgL (b := Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (J := sumCS (stdCS (n - 1))) (hδ := ((framePairs_nbF e T m).pos i).le) (m := ℓ + m + 1) (T (e i)).S.2.2
  obtain ⟨n₁, n₂, 𝒮, r₀, y, f, h𝒮, a1, a2, a3⟩ := exists_good_centre hB hℓ c₀ b₀ b1
  let g : Fin n₂ → ℝ × (Fin X.N → ℝ) →L[ℝ] (Fin n₂ → ℝ) := fun j => (f j).smulRight (Pi.single j 1)
  obtain ⟨σ, -, K⟩ := K 𝒮 h𝒮 (r₀ := r₀) (y := y) (f := g) a1 a2 fun k ξ => funext fun j => by
    rw [a3, Finset.sum_apply]; simp [g, Pi.single_apply]
  let 𝒮' : ∀ t, Stab ((sec (𝒟.hB' t) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (((𝒟.B' t).sp ℓ hℓ) m) (Fin n₁ → ℝ) (Fin n₂ → ℝ) := fun t =>
    ⟨ContinuousLinearMap.fst ℝ _ _ ∘L (𝒟.T' t).toContinuousLinearMap ∘L 𝒮.c, ∑ j, g j ∘L sev (𝒟.hB' t) (hℓ.trans (Nat.le_succ ℓ)) m ((𝒟.a t).τ.symm (y j))⟩
  refine ⟨T, hT, hj, ρ, θ, hM, _, c₀, κ, w, 𝒢, 𝒟, n₁, n₂, 𝒮, h𝒮, 𝒮', w1, w2, w3, w5, ?_⟩
  have K' := K (Q' := 𝒟.D) (fun t => Cpt.refl _) (by simp only [sub_self, norm_zero]; exact tendsto_const_nhds) (𝒮' := 𝒮') (ζ := fun _ => 𝒮.c) (Eventually.of_forall fun _ => a1) (fun x => tendsto_const_nhds) (Eventually.of_forall fun _ _ => rfl) (g := fun _ => g) (fun j => tendsto_const_nhds)
    (Eventually.of_forall fun t v => by simp only [𝒮', _root_.sum_apply]; rfl)
  exact K'.mono fun t ⟨h', h1⟩ => ⟨h', fun o => by rw [← h1 o, tr_self]⟩

/-- **An example with necks**: over the ellipsoid `S³` with an irrational parameter there is a chart at a building of height two with `M > 0` necks; `exists_necks_chart` gives fitted frames, with every choice of the coordinates at the interface pairs, and a family of surfaces with necks for all small positive `(r, a)`. So `exists_glued_chart_op` can be applied too. -/
theorem exists_necks_chart_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (d : WeightSequence (ellCJ hb)) (X : ChartData d) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem d X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u) (M : ℕ) (e : Fin M ≃ Pr X.B), X.B.top = 1 ∧ 0 < M ∧ Nonempty (Marking X) ∧ Nonempty (NodedSurface.sigma X.Y).S ∧
    (∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ) ∧ ∀ μ : Marking X, ∃ (T : ∀ j, PairFrameAt 𝒜 h j) (κ : Type) (w : κ → GlPar X) (𝒢 : GluedMaps (agrees_cen X) κ) (al : ∀ t, SurfLoc (mapBundle 𝒜 h.free) (mapBundle 𝒜 (𝒢.smooth t)) (mapTerm 𝒜 X.B.a X.B.u) (mapTerm 𝒜 (𝒢.a' t) (𝒢.u' t))) (N : ∀ t, NeckSurf (V := fun _ => SumV (GWMemoir.StdE (2 - 1))) (al t) (nbF e T) (fun _ => sumCS (stdCS (2 - 1))) (𝒢.R e t)),
      (∀ j, IsFitted 𝒜 h (T j)) ∧ IsMarked μ T ∧ Injective w ∧ (∀ᶠ v in 𝓝 (0 : GlPar X), v.Pos → v ∈ range w) ∧ (comap w (𝓝 0)).NeBot ∧ (∀ i, Tendsto (fun t => 𝒢.R e t i) (comap w (𝓝 0)) atTop) ∧ ∀ m k, SmallNecks (comap w (𝓝 0)) N (fun i => (T (e i)).S) (fun i => (endSystem d X.hB).w m (pairPt (e i, false))) k := by
  obtain ⟨d, X, 𝒜, h, h1, ⟨z⟩, hS, hB, -⟩ := SFT.Orientation.exists_necks_ellipsoid hb hirr
  have := hB
  have : Finite (Pr X.B) := by unfold Pr; infer_instance
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (Pr X.B)
  refine ⟨d, X, 𝒜, h, M, e.symm, h1, Fin.pos (e (.inl z)), ⟨(exists_marking 0).choose⟩, hS, hB, fun μ => ?_⟩
  obtain ⟨T, hT, hj, κ, w, 𝒢, w1, w2, w3, -, hR, al, N, -, -, n3⟩ := exists_necks_chart X 𝒜 h μ hB e.symm
  exact ⟨T, κ, w, 𝒢, al, N, hT, hj, w1, w2, w3, hR, n3⟩

end SFT.Orientation
