import SFT.Orientation.VariationsOnto
import SFT.Orientation.GlueConditions
import SFT.Orientation.NeckStabJoin

/-!
# The levels and the constraints are onto

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The anchors and the points of the constraints of a chart are different points off the punctures and nodal points, and the map of the building is transversal to the constraints. So on the sections which vanish at all punctures and nodal points the levels and the constraints together take all values, and they can be prescribed as
conditions of a stabilization at the centre.

* `exists_sec_values`: a section with prescribed values at finitely many points.
* **`ChartData.exists_levels_constraints`**: a section with prescribed levels and constraints.
* **`exists_good_centre_levels`**: a stabilization at the centre whose second conditions are the levels of two floors and the constraints on two parts of the points.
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

section Values

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}

variable (B A) in
/-- No constants. -/
def noFields : B.EndFields A PUnit.{1} where
  X := 0
  smooth _ _ _ := contMDiffAt_const
  proj _ _ _ := map_zero _
  mem _ ℓ m hℓ := by
    have e : B.cr A 0 = B.dbar 0 := funext fun y => by simp [cr]
    rw [LinearMap.zero_apply, e]; exact B.dbar_mem hℓ (zero_mem _)

/-- **A section with prescribed values at finitely many points** off the punctures and nodal points. -/
theorem exists_sec_values (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) {ι : Type*} [Finite ι] {y : ι → X.S} (hi : Injective y) (hy : ∀ j, y j ∉ W.pts) {w : ι → F} (hw : ∀ j, B.P (y j) (w j) = w j) :
    ∃ v : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ∀ j, sev hB (hℓ.trans (Nat.le_succ ℓ)) m (y j) v = w j := by
  classical
  have := Fintype.ofFinite ι
  have hS : ∀ j, (y '' {k | k ≠ j})ᶜ ∈ 𝓝 (y j) := fun j => ((toFinite _).image y).isClosed.isOpen_compl.mem_nhds fun ⟨k, h1, h2⟩ => h1 (hi h2)
  choose q hq hq' using fun j => exists_bump_sec hB (noFields B A) hℓ m (hy j) (hS j) (hw j)
  have e : ∀ x v, fullEv m hB (noFields B A) hℓ x (0, v) = sev hB (hℓ.trans (Nat.le_succ ℓ)) m x v := fun x v => add_zero _
  refine ⟨∑ k, q k, fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j (fun k _ hk => (e _ _).symm.trans (hq' k _ fun h2 => h2 ⟨j, hk.symm, rfl⟩)) fun h' => absurd (Finset.mem_univ _) h']
  exact (e _ _).symm.trans (hq j)

end Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X : ChartData δ}
  {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {m ℓ : ℕ}

/-- **The levels and the constraints are onto**, on the sections which vanish at all punctures and nodal points. -/
theorem _root_.SFT.ChartData.exists_levels_constraints (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (hℓ : 2 ≤ ℓ) (m : ℕ) (r : Fin (X.B.top + 1) → ℝ) (c : ∀ z : X.K.pts, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) :
    ∃ v : (sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, X.floorLev.lvl (fun y => sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m y v) = r ∧
      (X.pointCon 𝒜).conF (fun y => sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m y v) = c := by
  classical
  have ht := X.pointCon_isTransversal 𝒜 h
  have h0 : ∀ z : X.K.pts, ∃ w, (mapBundle 𝒜 h.free).P z.1 w = w ∧ (X.pointCon 𝒜).L z w = c z := fun z => by
    obtain ⟨v, hv⟩ := (ht z).2 (c z)
    have h1 := h.smooth _ ((X.pointCon 𝒜).off z)
    exact ⟨X.Srf.d (ambMap (emC X.L) X.B.a X.B.u) z.1 v, aP_d_ambMap 𝒜 (h1.1.mdifferentiableAt (by simp)) (h1.2.mdifferentiableAt (by simp)) v, hv⟩
  choose w hw hwc using h0
  have h1 : ∀ (y : X.Srf.S) (s : ℝ), (mapBundle 𝒜 h.free).P y ((s, 0) : ℝ × (Fin X.N → ℝ)) = (s, 0) := fun y s => aP_one 𝒜 _ s
  let f : X.Srf.S → ℝ × (Fin X.N → ℝ) := fun y => if hy : y ∈ X.K.pts then w ⟨y, hy⟩ + (r (X.floorLev.fl y), 0) else (r (X.floorLev.fl y), 0)
  have hf : ∀ y, (mapBundle 𝒜 h.free).P y (f y) = f y := fun y => by
    by_cases hy : y ∈ X.K.pts
    · have e : f y = w ⟨y, hy⟩ + (r (X.floorLev.fl y), 0) := dif_pos hy
      rw [e, map_add, h1, hw ⟨y, hy⟩]
    · have e : f y = (r (X.floorLev.fl y), 0) := dif_neg hy
      rw [e, h1]
  have : Finite X.condPts := X.condPts_finite
  obtain ⟨v, hv⟩ := exists_sec_values (B := mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (isMatched_mapBundle 𝒜 h.free) hℓ m (y := fun x : X.condPts => x.1) Subtype.val_injective (fun x => by rw [free_pts]; exact X.condPts_notMem x.2) (w := fun x => f x.1) fun x => hf _
  have hl : X.floorLev.lvl (fun y => sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m y v) = r := funext fun i => X.floorLev.lvl_const fun x hx => by
    have e : f x = (r (X.floorLev.fl x), 0) := dif_neg fun hK => (X.pointCon 𝒜).anchor ⟨x, hK⟩ i hx
    rw [hv ⟨x, Or.inl ⟨i, hx⟩⟩, e, X.floorLev.floor i x hx]
  refine ⟨v, hl, funext fun z => ?_⟩
  have e : f z.1 = w z + (r (X.floorLev.fl z.1), 0) := dif_pos z.2
  change (X.pointCon 𝒜).L z (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m z.1 v - (X.floorLev.lvl _ (X.floorLev.fl z.1), 0)) = c z
  rw [hl, hv ⟨z.1, Or.inr z.2⟩, e, add_sub_cancel_right, hwc]

variable {M : ℕ} {e : Fin M ≃ Pr X.B} {T : ∀ j, PairFrameAt 𝒜 h j}

set_option maxHeartbeats 1000000 in
/-- **A stabilization at the centre with the levels and the constraints among its conditions.** Let `j_u ≠ j_v` be two floors and `β` a decomposition of the points of the constraints. There is a stabilization `𝒮` which is good at the operator of the centre, by forms which vanish near the punctures of the pairs and by sums of values at points off them,
as in `exists_glued_chart_read`; its second conditions are the levels of the floors `j_u`, `j_v` and the constraints on the two parts, for the section `ξ` with the constants `k`. -/
theorem exists_good_centre_levels (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hℓ : 2 ≤ ℓ) (c₀ : Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp ℓ hℓ) m)) (b₀ : (NodedSurface.sigma X.Y).S → Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) {R₀ : ℝ}
    (hb : ∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e T b i).φ.target → b₀ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) k = (nbF e T b i).Λ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) ((k i).1 (tt b p.2 : S¹)))
    {ju jv : Fin (X.B.top + 1)} (hj : ju ≠ jv) (β : X.K.pts → Bool) :
    ∃ (n₁ n₂ : ℕ) (ι : Type) (_ : Fintype ι) (𝒮 : Stab (Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (((mapBundle 𝒜 h.free).sp ℓ hℓ) m) (Fin n₁ → ℝ)
        ((Fin n₂ → ℝ) × ((ℝ × ℝ) × ((∀ z : {z // β z = true}, RN (X.K.type z.1).d × (Fin (levN X z.1) → ℝ)) × (∀ z : {z // β z = false}, RN (X.K.type z.1).d × (Fin (levN X z.1) → ℝ)))))) (r₀ : ℝ)
      (y : ι → (NodedSurface.sigma X.Y).S) (f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] (Fin n₂ → ℝ) × ((ℝ × ℝ) × ((∀ z : {z // β z = true}, RN (X.K.type z.1).d × (Fin (levN X z.1) → ℝ)) × (∀ z : {z // β z = false}, RN (X.K.type z.1).d × (Fin (levN X z.1) → ℝ))))),
      𝒮.Good (colsOp c₀ (crF m (isMatched_mapBundle 𝒜 h.free) hℓ (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB))) ∧ (∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev hℓ m z (𝒮.c x) = 0) ∧
      (∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀) ∧ (∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m (y j) ξ + b₀ (y j) k)) ∧
      (∀ j v, y j ∉ X.condPts → (f j v).2 = 0) ∧
      ∀ η : (NodedSurface.sigma X.Y).S → ℝ × (Fin X.N → ℝ), (∑ j, f j (η (y j))).2 = ((X.floorLev.lvl η ju, X.floorLev.lvl η jv), ((fun z : {z // β z = true} => (X.pointCon 𝒜).conF η z.1), (fun z : {z // β z = false} => (X.pointCon 𝒜).conF η z.1))) := by
  classical
  have : Fintype X.condPts := X.condPts_finite.fintype
  obtain ⟨g, hg⟩ := ChartData.exists_condSum_parts (X' := X) 𝒜 ju jv β
  obtain ⟨n₁, n₂, n₃, 𝒮, r₀, y, f, s1, s2, s3, s4, s5, s6, s7, -⟩ := exists_good_centre_join (m := m) hB hℓ c₀ b₀ hb (y₀ := fun x : X.condPts => x.1) (fun x => by rw [free_pts]; exact X.condPts_notMem x.2) g fun q => by
    obtain ⟨v, h1, h2⟩ := X.exists_levels_constraints 𝒜 h hℓ m (fun i => if i = ju then q.1.1 else q.1.2) fun z => if hz : β z = true then q.2.1 ⟨z, hz⟩ else q.2.2 ⟨z, Bool.eq_false_iff.2 hz⟩
    refine ⟨(0, v), ?_⟩
    simp only [map_zero, add_zero]
    refine (hg fun y => sev (isMatched_mapBundle 𝒜 h.free) (hℓ.trans (Nat.le_succ ℓ)) m y v).symm.trans ?_
    rw [h1, h2]
    refine Prod.ext (Prod.ext (if_pos rfl) (if_neg hj.symm)) (Prod.ext (funext fun z => dif_pos z.2) (funext fun z => ?_))
    exact dif_neg (by rw [z.2]; exact Bool.false_ne_true)
  refine ⟨n₁, n₂, Fin n₃ ⊕ X.condPts, inferInstance, 𝒮, r₀, y, f, s1, s2, s3, s4, ?_, fun η => ?_⟩
  · rintro (j | x) v hj'
    exacts [s6 j v, absurd (by rw [s5 x]; exact x.2) hj']
  · rw [Fintype.sum_sum_type, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Finset.sum_eq_zero fun j _ => s6 j _, zero_add, hg]
    exact Finset.sum_congr rfl fun x _ => by rw [s7, s5]

end SFT.Orientation
