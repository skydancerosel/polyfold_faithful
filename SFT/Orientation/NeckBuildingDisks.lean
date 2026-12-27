import SFT.Orientation.NeckGlueDisks
import SFT.Orientation.NeckFit

/-!
# The frames at the glued necks of a building, in the coordinates of the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §8.2, §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.1 and §4.4.

Let `x` be a point in the domain of the gluing of a building: gluing parameters at the interfaces and at the nodal pairs inside the floors, and maps on the floors. The glued pairs are those with a gluing parameter `≠ 0`; there may be none, and several at one floor.

* `gluedPairs x`: the glued pairs; `gpC`, `gpX`: the first point of a pair as a nodal point of a piece; `pairNode_gp`.
* **`diskFrames_building`**: if the rotations of the two frames of every glued pair add up to the twist of the gluing parameter modulo `1`, and the necks have length `≥ 14`, then the frames satisfy `DiskFrames`.
* **`exists_pairFrames_twist`**: there are frames with this property for all points `x` with the twists of the building at the interfaces and positive real gluing parameters at the nodes.
* `pairFrame_weight`: the weights at the two points of a pair agree.
* **`neckGlue_building`**: the glued surface satisfies `NeckGlue`, if the frames are defined on the discs `s > R_j - 6`; this holds near the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm
open GWMemoir.Neck (glLength glTwist)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame BuildingDisks NodedSurface SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The glued pairs -/

section Pairs

variable {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- **The glued pairs**: those with a gluing parameter `≠ 0`. -/
abbrev GluedPairs (x : (GSp δ hB N) 0) : Type := {j : IfacePair B ⊕ FloorNode B // pairGl x j ≠ 0}

lemma pairPt_nodal (q : (IfacePair B ⊕ FloorNode B) × Bool) : (pairPt q).2 ∈ nodalPts (Y (pairPt q).1) := by
  obtain ⟨j, b⟩ := q
  obtain ⟨c, y, h1, -⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := B) j b)
  rw [h1]; exact y.2

variable (x : (GSp δ hB N) 0)

/-- The piece of a glued pair. -/
def gpC (j : GluedPairs x) : I := (pairPt (j.1, false)).1

/-- The first point of a glued pair, as a nodal point of its piece. -/
def gpX (j : GluedPairs x) : nodalPts (Y (gpC x j)) := ⟨(pairPt (j.1, false)).2, pairPt_nodal _⟩

/-- **The points of a glued pair.** -/
theorem pairNode_gp (b : Bool) (j : GluedPairs x) : (⟨gpC x j, (pairNode (gpX x) b j).1⟩ : (NodedSurface.sigma Y).S) = pairPt (j.1, !b) := by
  cases b
  · obtain ⟨c, y, h1, h2⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := B) j.1 false)
    have key : ∀ (z : (NodedSurface.sigma Y).S) (hz : z.2 ∈ nodalPts (Y z.1)), z = ⟨c, y.1⟩ → (⟨z.1, (partner ⟨z.2, hz⟩).1⟩ : (NodedSurface.sigma Y).S) = ⟨c, (partner y).1⟩ := by rintro _ hz rfl; rfl
    exact (key _ (pairPt_nodal _) h1).trans h2.symm
  · rfl

lemma sigma_nodal_ext {c c' : I} {y : nodalPts (Y c)} {y' : nodalPts (Y c')} (h : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) = ⟨c', y'.1⟩) : (⟨c, y⟩ : Σ c, nodalPts (Y c)) = ⟨c', y'⟩ := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨y', hy'⟩ := y'
  cases h; rfl

end Pairs

/-! ## 2. The frames -/

section Frames

variable {𝔅 : BuildingDisks B} {hB : B.IsBuilding 3 (δ.δ 0).δ} {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
  {W : EndSystem (NodedSurface.sigma Y)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℬ : W.EndBundle F} {A : (NodedSurface.sigma Y).S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}
  (T : ∀ j : GluedPairs x, PairFrame ℬ A J₀ (pairPt (j.1, false)) (pairPt (j.1, true)) (𝔅.chart (pairPt (j.1, false))) (𝔅.chart (pairPt (j.1, true))))

/-- The two frames of a pair, the first one at `true`. -/
def gpF (b : Bool) (j : GluedPairs x) : ℬ.Frame V A := bif b then (T j).Φ₁ else (T j).Φ₂

/-- Half of the length of the neck. -/
def gpR (x : (GSp δ hB N) 0) (j : GluedPairs x) : ℝ := glLength (pairGl x j.1) / 2

/-- The rotations of the two frames. -/
def gpθ (b : Bool) (j : GluedPairs x) : ℝ := bif b then (T j).ϑ₁ else (T j).ϑ₂

lemma gpF_x (b : Bool) (j : GluedPairs x) : (gpF T b j).x = pairPt (j.1, !b) := by
  cases b
  exacts [(T j).at₂, (T j).at₁]

lemma gpF_J (b : Bool) (j : GluedPairs x) : (gpF T b j).J₀ = J₀ := by
  cases b
  exacts [(T j).J₂, (T j).J₁]

lemma gpF_chart (b : Bool) (j : GluedPairs x) : (gpF T b j).φ = rotChart (gpθ T b j) (𝔅.chart (pairPt (j.1, !b))) := by
  cases b
  exacts [(T j).chart₂, (T j).chart₁]

/-- **The weights at the two points of a pair agree.** -/
theorem pairFrame_weight (m : ℕ) (b : Bool) (j : GluedPairs x) : W.w m (gpF T b j).x = W.w m (pairPt (j.1, false)) := by
  rw [gpF_x]
  cases b
  exacts [(T j).weight m, rfl]

include hx in
/-- **The frames at the glued pairs of a building satisfy `DiskFrames`.** `R_j` is half of the length of the neck. -/
theorem diskFrames_building (tw : ∀ j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl x j.1) + n) (le : ∀ j : GluedPairs x, 14 ≤ glLength (pairGl x j.1)) :
    DiskFrames (k := fun c => (Y c).j) 𝔅.𝒟 (gluePar x) (gpF T) (gpR x) (gpC x) (gpX x) fun b j => expPolar (0, -gpθ T b j) where
  chart b j p hp := by
    have hf : (⟨gpC x j, (pairNode (gpX x) b j).1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
      Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 (pairNode (gpX x) b j).2)
    have e : (gpF T b j).φ = rotChart (gpθ T b j) (sigmaChart (gpC x j) ((𝔅.𝒟 (gpC x j)).chart (pairNode (gpX x) b j))) := by
      rw [gpF_chart, ← pairNode_gp, chart_nodal' _ hf]
    rw [e]
    refine ⟨?_, ?_⟩
    · change _ ∈ (sigmaChart _ _).source
      rw [sigmaChart_source]; exact ⟨p, hp.1, rfl⟩
    · change Complex.exp (2 * Real.pi * (gpθ T b j * Complex.I)) * sigmaChart _ _ (⟨gpC x j, p⟩ : (NodedSurface.sigma Y).S) = _
      rw [sigmaChart_apply]; congr 1
      simp only [expPolar]; congr 1; push_cast; ring
  norm b j := by rw [GWMemoir.norm_expPolar]; simp
  par j := by
    obtain ⟨m, hm⟩ := tw j
    have h1 : (gluePar x (gpC x j)).at' (gpX x j) = gluingConst (pairGl x j.1) := by
      rw [gluePar_at hx, show (⟨gpC x j, (gpX x j).1⟩ : (NodedSurface.sigma Y).S) = pairPt (j.1, false) from rfl, show (⟨gpC x j, (partner (gpX x j)).1⟩ : (NodedSurface.sigma Y).S) = pairPt (j.1, true) from pairNode_gp x false j]
      rw [← pairGl_eq]
    rw [h1, gluingConst_eq j.2, ← GWMemoir.General.expPolar_add, ← GWMemoir.General.expPolar_add]
    have e : ((glLength (pairGl x j.1), glTwist (pairGl x j.1)) : ℝ × ℝ) + ((0, -gpθ T true j) + (0, -gpθ T false j)) = ((2 * gpR x j, 0 + ((-m : ℤ) : ℝ)) : ℝ × ℝ) := by
      refine Prod.ext ?_ ?_
      · change glLength (pairGl x j.1) + (0 + 0) = 2 * (glLength (pairGl x j.1) / 2); ring
      · change glTwist (pairGl x j.1) + (-(T j).ϑ₁ + -(T j).ϑ₂) = 0 + ((-m : ℤ) : ℝ); push_cast; linarith
    rw [e]; exact GWMemoir.expPolar_add_int _ _ _
  all c y hy := by
    obtain ⟨j, b, h1, h2⟩ := exists_pair (hB := hB) (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩ : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ _)
    have h0 : pairGl x j ≠ 0 := fun h => hy (by rw [gluePar_at hx, ← h1, ← h2, glPar_pair, h, gluingConst_zero])
    refine ⟨!b, ⟨j, h0⟩, sigma_nodal_ext ?_⟩
    rw [pairNode_gp, Bool.not_not]; exact h1.symm
  inj b j b' j' h := by
    have h1 : (⟨gpC x j, (pairNode (gpX x) b j).1⟩ : (NodedSurface.sigma Y).S) = ⟨gpC x j', (pairNode (gpX x) b' j').1⟩ := congrArg (fun z : Σ c, nodalPts (Y c) => (⟨z.1, z.2.1⟩ : (NodedSurface.sigma Y).S)) h
    rw [pairNode_gp, pairNode_gp] at h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (pairPt_injective hB h1)
    exact Prod.ext (Bool.not_inj h3) (Subtype.ext h2)
  le j := by change 7 ≤ glLength _ / 2; linarith [le j]

include hx in
/-- **The glued surface of a building satisfies `NeckGlue`**, if the frames are defined for `s > R_j - 6`. `W` has only punctures as points with weights at the glued pairs, for example `W = (endSystem δ hB).free`. -/
theorem neckGlue_building (tw : ∀ j, ∃ n : ℤ, (T j).ϑ₁ + (T j).ϑ₂ = glTwist (pairGl x j.1) + n) (le : ∀ j : GluedPairs x, 14 ≤ glLength (pairGl x j.1)) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j)
    {W' : EndSystem (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk)} (G : GlueEnds hk W W') (hΓ : ∀ j : GluedPairs x, ∀ b, pairPt (j.1, b) ∈ W.Γ) (sub : ∀ b j, cap (gpF T b j) (gpR x j - 6) ⊆ (gpF T b j).U) :
    NeckGlue (X := NodedSurface.sigma Y) W' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk) (MultiDisks.dom 𝔅.𝒟 (gluePar x)) (gpF T) (gpR x) :=
  (diskFrames_building hx T tw le).neckGlue hk G (fun b j => by rw [gpF_x]; exact hΓ j _) sub

end Frames

/-! ## 3. Frames fitted to the twists -/

section Fit

open SFT.Filler (emC PairFrameAt exists_pairFrame_fit_asy exists_pairFrame_fit_node_asy)

variable [T2Space Q] {X : ChartData δ} (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-- The twist of the gluing parameter at an interface. -/
theorem glTwist_iface {hB : B.IsBuilding 3 (δ.δ 0).δ} {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (z : IfacePair B) (h0 : pairGl x (.inl z) ≠ 0) : ∃ n : ℤ, glTwist (pairGl x (.inl z)) = ((ZSp.par x.2.2).1 z).2.2.2 + n := by
  have hT := perOf_pos (B := B) z.1.1
  obtain ⟨-, h2, h3⟩ := mem_glueDom_iff.1 hx
  have hr : 0 < x.1 (ifaceIdx hB z) := by
    refine lt_of_le_of_ne (h2 _).1 fun e => h0 ?_
    have hd : (x.1 (ifaceIdx hB z), (ifPar hB z x.2.2).2.1 - (ifPar hB z x.2.2).1) ∈ rhoDomain (perOf B z.1.1) := by rw [← e]; exact zero_mem_rhoDomain hT _
    exact (orbitGluing_eq_zero_iff hd _).2 e.symm
  refine glTwist_orbitGluing hr (mem_rhoDomain_of_nonneg hT hr ?_) _
  have h4 := (h3 z).resolve_left hr.ne'
  have h5 : (0 : ℝ) < Real.exp 4 - Real.exp 1 := sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))
  exact ((mul_pos hT h5).trans h4).le

/-- `exists_pairFrames_twist`, with frames which tend to their limits with all derivatives and all weights. -/
theorem exists_pairFrames_twist_asy (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hl : ∀ m, (bld X.hB).IsLevel δ m) : ∃ T : ∀ j, PairFrameAt 𝒜 h j, (∀ j, (T j).IsAsy) ∧ ∀ x : (GSp δ X.hB X.N) 0, x ∈ glueDom X.hB →
    (∀ z, ((ZSp.par x.2.2).1 z).2.2.2 = ((ZSp.par X.v₀).1 z).2.2.2) → (∀ e, 0 ≤ (x.2.1 e).re ∧ (x.2.1 e).im = 0) → ∀ j : GluedPairs x, ∃ n : ℤ, (T j.1).ϑ₁ + (T j.1).ϑ₂ = glTwist (pairGl x j.1) + n := by
  have key : ∀ j, ∃ T : PairFrameAt 𝒜 h j, T.IsAsy ∧ ∀ x : (GSp δ X.hB X.N) 0, x ∈ glueDom X.hB → (∀ z, ((ZSp.par x.2.2).1 z).2.2.2 = ((ZSp.par X.v₀).1 z).2.2.2) → (∀ e, 0 ≤ (x.2.1 e).re ∧ (x.2.1 e).im = 0) →
      pairGl x j ≠ 0 → ∃ n : ℤ, T.ϑ₁ + T.ϑ₂ = glTwist (pairGl x j) + n := by
    rintro (z | e)
    · obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
      obtain ⟨γ, hγ, hγ'⟩ := X.L.mem _ P hP
      obtain ⟨ψ, hψ⟩ := lemma_18_13_std (J := J) P.2 γ hγ
      obtain ⟨T, t1, t2, -, -, -, t6⟩ := exists_pairFrame_fit_asy 𝒜 h hB z hP hγ' hψ ⟨γ, hγ, hψ⟩
      refine ⟨T, t6, fun x hx h1 _ h0 => ?_⟩
      obtain ⟨m, hm⟩ := glTwist_iface hx z h0
      refine ⟨-m, ?_⟩
      rw [hm, t1, t2, h1]; push_cast; ring
    · obtain ⟨g, l, Fr⟩ := exists_constFrame 𝒜 (X.B.u (nodeL e))
      obtain ⟨T, t1, t2, -, -, -, t6⟩ := exists_pairFrame_fit_node_asy 𝒜 h hl e Fr
      refine ⟨T, t6, fun x _ _ h2 _ => ⟨0, ?_⟩⟩
      have h3 : Complex.arg (x.2.1 e) = 0 := Complex.arg_eq_zero_iff.2 (h2 e)
      change _ = -Complex.arg (x.2.1 e) / (2 * Real.pi) + _
      rw [t1, t2, h3]; simp
  choose T hT' hT using key
  exact ⟨T, hT', fun x h1 h2 h3 j => hT j.1 x h1 h2 h3 j.2⟩

/-- **Frames at all necks which are fitted to the twists.** They can be used for all `x` with the twists of the building at the interfaces and with positive real gluing parameters, or `0`, at the nodes. -/
theorem exists_pairFrames_twist (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hl : ∀ m, (bld X.hB).IsLevel δ m) : ∃ T : ∀ j, PairFrameAt 𝒜 h j, ∀ x : (GSp δ X.hB X.N) 0, x ∈ glueDom X.hB →
    (∀ z, ((ZSp.par x.2.2).1 z).2.2.2 = ((ZSp.par X.v₀).1 z).2.2.2) → (∀ e, 0 ≤ (x.2.1 e).re ∧ (x.2.1 e).im = 0) → ∀ j : GluedPairs x, ∃ n : ℤ, (T j.1).ϑ₁ + (T j.1).ϑ₂ = glTwist (pairGl x j.1) + n :=
  let ⟨T, _, hT⟩ := exists_pairFrames_twist_asy 𝒜 h hB hl
  ⟨T, hT⟩

end Fit

end SFT.Orientation
