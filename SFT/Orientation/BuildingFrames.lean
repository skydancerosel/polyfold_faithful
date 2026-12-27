import SFT.Orientation.BuildingEnds
import SFT.Building.IndexAddFloor
import SFT.Building.IndexGlueOrbitChart

/-!
# Frames at the necks of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §8.2, §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

The necks of a building are the pairs of punctures at the interfaces and the nodal pairs inside the floors. At both points of a pair the complex structure is constant in a suitable frame, and the two frames have the same limit `G(t)`, read as `G(-t)` at the second point.

* `PairFrame`: frames at two points `x`, `y` with the loops `S(t)` and `-S(-t)`, in given coordinates up to rotations, with their limits. `PairFrame.ofForms`: two asymptotic forms with matching data give such frames; `PairFrame.framePairs`: a family of them satisfies `FramePairs`.
* `exists_constFrame`: a constant frame of `T(ℝ × Q)` at a point.
* **`exists_pairFrame`**: they exist for every neck of a building of all classes, in the coordinates of the discs up to rotations.
* `exists_endCut_disc`: cut-off functions with support in the discs.
* **`IsReadSection.exists_neck_ends`**: the linearized filled section at a building satisfies `SurfaceEnds` for all necks; the hypotheses of `IsReadSection.exists_surfaceEnds` on the frames can be met for every building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient IsSymm IsLoopSmooth kerLoops SumV sumCS SmLoop sumSmLoop)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

/-! ## 1. Two frames with matching limits -/

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle SFT.Glue

section General

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An asymptotic form is one for the bundle whose sections vanish at all points with weights. -/
def asymFree {x : X.S} (Ψ : B.AsymForm V A x) : B.free.AsymForm V A x where
  φ := Ψ.φ
  hφ := Ψ.hφ
  J₀ := Ψ.J₀
  S := Ψ.S
  symm := Ψ.symm
  smooth_S := Ψ.smooth_S
  gap := Ψ.gap
  G := Ψ.G
  L := Ψ.L
  a := Ψ.a
  smooth_G := Ψ.smooth_G
  smooth_L := Ψ.smooth_L
  smooth_a := Ψ.smooth_a
  per_G := Ψ.per_G
  per_L := Ψ.per_L
  per_a := Ψ.per_a
  inv := Ψ.inv
  lim_P := Ψ.lim_P
  lim_K := Ψ.lim_K
  lim_A := Ψ.lim_A
  eq_S := Ψ.eq_S

variable (B A) in
/-- **Frames at the two points `x`, `y` of a neck**, in the coordinates `φx`, `φy` up to rotations: the loops are `S` at `x` and `S~(t) = -S(-t)` at `y`, the limits are `G(t)` at `x` and `G(-t)` at `y`. The weights at the two points agree and are smaller than the eigenvalues `≠ 0` of the asymptotic operator. -/
structure PairFrame (J₀ : ComplexStr V) (x y : X.S) (φx φy : OpenPartialHomeomorph X.S ℂ) where
  S : SmLoop V
  G : ℝ → V →L[ℝ] F
  L : ℝ → F →L[ℝ] V
  Φ₁ : B.Frame V A
  Φ₂ : B.Frame V A
  at₁ : Φ₁.x = x
  at₂ : Φ₂.x = y
  nhd₁ : Φ₁.x ∈ Φ₁.U
  nhd₂ : Φ₂.x ∈ Φ₂.U
  J₁ : Φ₁.J₀ = J₀
  J₂ : Φ₂.J₀ = J₀
  S₁ : Φ₁.S = S.1
  S₂ : Φ₂.S = negLoop S.1
  ϑ₁ : ℝ
  ϑ₂ : ℝ
  chart₁ : Φ₁.φ = rotChart ϑ₁ φx
  chart₂ : Φ₂.φ = rotChart ϑ₂ φy
  lim₁ : LimAt Φ₁ (fun t => G t ∘L (J₀.J ∘L L t)) G L
  lim₂ : LimAt Φ₂ (fun t => G (-t) ∘L (J₀.J ∘L L (-t))) (fun t => G (-t)) fun t => L (-t)
  weight : ∀ m, W.w m y = W.w m x
  gap : ∀ m, ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), |ν| ≤ W.w m x → ν = 0

variable {J₀ : ComplexStr V} {x y : X.S} {φx φy : OpenPartialHomeomorph X.S ℂ}

/-- **Two asymptotic forms with matching data give frames at the neck.** -/
theorem PairFrame.ofForms (hA : B.IsZeroOrder A) (hx : x ∈ W.pts) (hy : y ∈ W.pts) (S : SmLoop V) (Ψ₁ : B.AsymForm V A x) (Ψ₂ : B.AsymForm V A y) (j₁ : Ψ₁.J₀ = J₀) (j₂ : Ψ₂.J₀ = J₀) (s₁ : Ψ₁.S = S.1) (s₂ : Ψ₂.S = negLoop S.1)
    {ϑ₁ ϑ₂ : ℝ} (c₁ : Ψ₁.φ = rotChart ϑ₁ φx) (c₂ : Ψ₂.φ = rotChart ϑ₂ φy) (hG : ∀ t, Ψ₂.G t = Ψ₁.G (-t)) (hL : ∀ t, Ψ₂.L t = Ψ₁.L (-t)) (hw : ∀ m, W.w m y = W.w m x)
    (gap : ∀ m, ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), |ν| ≤ W.w m x → ν = 0) : Nonempty (PairFrame B A J₀ x y φx φy) := by
  obtain ⟨Θ₁, a1, a2, a3, a4, a5, a6⟩ := exists_limAt Ψ₁ hA hx
  obtain ⟨Θ₂, b1, b2, b3, b4, b5, b6⟩ := exists_limAt Ψ₂ hA hy
  have eG : Ψ₂.G = fun t => Ψ₁.G (-t) := funext hG
  have eL : Ψ₂.L = fun t => Ψ₁.L (-t) := funext hL
  rw [j₁] at a6
  rw [j₂, eG, eL] at b6
  exact ⟨⟨S, Ψ₁.G, Ψ₁.L, Θ₁, Θ₂, a1, b1, a2, b2, a3.trans j₁, b3.trans j₂, a4.trans s₁, b4.trans s₂, ϑ₁, ϑ₂, a5.trans c₁, b5.trans c₂, a6, b6, hw, gap⟩⟩

/-- **A family of frames at necks satisfies `FramePairs`.** -/
theorem PairFrame.framePairs {𝒩 : Type*} {x y : 𝒩 → X.S} {φx φy : 𝒩 → OpenPartialHomeomorph X.S ℂ} (T : ∀ n, PairFrame B A J₀ (x n) (y n) (φx n) (φy n)) (hx : ∀ n, x n ∈ W.Γ) (hy : ∀ n, y n ∈ W.Γ) (ix : Injective x) (iy : Injective y) (m : ℕ) :
    FramePairs (V := fun _ : 𝒩 => V) (fun n => (T n).Φ₁) (fun n => (T n).Φ₂) m (fun _ => J₀) (fun n => (T n).S.1) (fun n => W.w m (x n)) where
  mem₁ n := by rw [(T n).at₁]; exact hx n
  mem₂ n := by rw [(T n).at₂]; exact hy n
  nhd₁ n := (T n).nhd₁
  nhd₂ n := (T n).nhd₂
  inj₁ n n' h := ix ((T n).at₁.symm.trans (Eq.trans h (T n').at₁))
  inj₂ n n' h := iy ((T n).at₂.symm.trans (Eq.trans h (T n').at₂))
  J₁ n := (T n).J₁
  J₂ n := (T n).J₂
  S₁ n := (T n).S₁
  S₂ n := (T n).S₂
  δ₁ n := by rw [(T n).at₁]
  δ₂ n := by rw [(T n).at₂]; exact (T n).weight m
  symm n := (T n).S.2.1
  smooth n := (T n).S.2.2
  pos n := W.w_pos m _
  gap n := (T n).gap m

end General

/-! ## 2. Constant frames -/

section Const

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- **A complex frame of `T(ℝ × Q)` at a point `q`**, as a frame over the constant loop. -/
theorem exists_constFrame (q : Q) : ∃ (g : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ)) (l : ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))),
    LoopFrame 𝒜 (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 (fun _ => Φ q) (fun _ => g) fun _ => l := by
  have hV : Global.IsCxMap (CxE n) (𝒜.aK (Φ q)) := isCxMap_aK 𝒜 q
  set J₀ := sumCS (stdCS (n - 1))
  have hd : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 * finrank ℂ (CxE n) := by
    have h2 : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 + 2 * (n - 1) :=
      ((WithLp.linearEquiv 2 ℝ (ℂ × GWMemoir.StdE (n - 1))).finrank_eq).trans (by rw [finrank_prod, Complex.finrank_real_complex, GWMemoir.finrank_stdE])
    have h3 := H.one_le
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨g₀, a1, a2⟩ := Global.exists_fib hV
  obtain ⟨e, he⟩ := Global.exists_cx_equiv (CxE n) (J₀.J : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] _) J₀.sq hd
  let g : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ) := g₀ ∘L (e : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n)
  let l : ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1)) := (e.symm : CxE n →L[ℝ] SumV (GWMemoir.StdE (n - 1))) ∘L Global.lInv g₀ (𝒜.aK (Φ q))
  have hlg : ∀ v, l (g v) = v := fun v => (congrArg e.symm (Global.lInv_left a1 a2 (e v))).trans (e.symm_apply_apply v)
  have hgl : ∀ w, g (l w) = 𝒜.aP (Φ q) w := fun w => by
    change g₀ (e (e.symm _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (Global.lInv_right hV a1 a2 w).trans (by rw [𝒜.aK_aK, neg_neg])
  have hKg : ∀ v, 𝒜.aK (Φ q) (g v) = g (J₀.J v) := fun v => by
    change 𝒜.aK (Φ q) (g₀ (e v)) = g₀ (e (J₀.J v))
    rw [a2, he]
  have hAg : ∀ v, 𝒜.A (Φ q) (g v) = g (J₀.J v) := fun v => by
    have h1 : 𝒜.aP (Φ q) (g v) = g v := by rw [← hgl, hlg]
    rw [← hKg]
    change _ = 𝒜.A (Φ q) (𝒜.aP (Φ q) (g v))
    rw [h1]
  refine ⟨g, l, contDiff_const, contDiff_const, fun _ => rfl, fun _ => rfl, fun _ => hlg, fun _ => hgl, fun _ => hAg, fun t v => ?_⟩
  rw [deriv_const, deriv_const, _root_.zero_apply, map_zero, show ((0 : ℝ), (0 : ι → ℝ)) = 0 from rfl, map_zero, add_zero, map_zero]
  rfl

end Const

end SFT.Orientation

/-! ## 3. The necks of a building -/

namespace SFT.Filler

open SFT SFT.Orientation BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-- **The frames at a neck of a building**: a pair of an interface, or a nodal pair inside a floor. -/
abbrev PairFrameAt (j : IfacePair X.B ⊕ FloorNode X.B) : Type :=
  PairFrame (mapBundle 𝒜 h).free (mapTerm 𝒜 X.B.a X.B.u) (sumCS (stdCS (n - 1))) (pairPt (j, false)) (pairPt (j, true)) (X.𝓕.𝔅.chart (pairPt (j, false))) (X.𝓕.𝔅.chart (pairPt (j, true)))

theorem pairPt_mem_free (j : (IfacePair X.B ⊕ FloorNode X.B) × Bool) : pairPt j ∈ (endSystem δ X.hB).free.Γ := pairPt_mem_pts X j

/-- The two points of a nodal pair inside a floor. -/
theorem isNode_nodeL (e : FloorNode X.B) : X.B.IsNode (nodeL e) (nodeR e) := by
  refine ⟨node_mem e, ?_⟩
  rcases X.hB.floor_node _ _ (node_mem e) with h1 | h1 | h1
  · exact h1
  · exact absurd (Or.inl (Or.inr ⟨_, h1⟩)) (nodeL_notMem e)
  · exact absurd (Or.inr (Or.inr ⟨_, h1⟩)) (nodeL_notMem e)

/-- **Frames exist at the pairs of the interfaces.** The loops are those of the asymptotic operator of the periodic orbit. -/
theorem exists_pairFrame_iface (hl : ∀ m, (bld X.hB).IsLevel δ m) (z : IfacePair X.B) : Nonempty (PairFrameAt 𝒜 h (.inl z)) := by
  obtain ⟨γ, ψ, hψ⟩ := exists_trivs J
  obtain ⟨𝒪', ϑ, h1, h2⟩ := exists_orbitData_chart (α := bld X.hB) hl hψ (fun x => X.𝓕.𝔅.chart x.1) (fun x => chart_hol _)
  let x : (endSystem δ X.hB).Γ := ⟨z.1.1, (iface_punct z).1⟩
  let y : (endSystem δ X.hB).Γ := ⟨z.1.2, (iface_punct z).2⟩
  have ex : 𝒪'.ε x = 1 := Building.eps_pos (α := bld X.hB) 𝒪' x (Or.inr ⟨_, z.2⟩)
  have ey : 𝒪'.ε y = -1 := Building.eps_neg (α := bld X.hB) 𝒪' y (Or.inr ⟨_, z.2⟩)
  obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
  have ho : X.B.orbit z.1.1 = X.B.orbit z.1.2 := X.hB.orbit_iface _ _ z.2
  obtain ⟨p1, p2⟩ := h2 x P hP
  obtain ⟨q1, q2⟩ := h2 y P (ho.symm.trans hP)
  let 𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u := 𝒪'
  have eP : 𝒪.P y = 𝒪.P x := q1.trans p1.symm
  have eψ : 𝒪.ψ y = 𝒪.ψ x := q2.trans p2.symm
  obtain ⟨Ψ₁, a1, a2, a3, a4, a5⟩ := 𝒪.exists_asymForm_eq 𝒜 h x
  obtain ⟨Ψ₂, b1, b2, b3, b4, b5⟩ := 𝒪.exists_asymForm_eq 𝒜 h y
  have l1 : 𝒪.loop x = sumSmLoop (𝒪.orb x) := if_pos ex
  have l2 : 𝒪.loop y = (sumSmLoop (𝒪.orb x)).neg := by
    rw [← orb_congr (𝒪₁ := 𝒪) (𝒪₂ := 𝒪) eP eψ]
    exact if_neg (by change ¬ 𝒪'.ε y = 1; rw [ey]; norm_num)
  have es : ∀ t : ℝ, 𝒪.sk y * t = 𝒪.sk x * -t := fun t => by
    have s1 : 𝒪.sk x = (𝒪.P x).k := by rw [OrbitData.sk]; change 𝒪'.ε x * _ = _; rw [ex, one_mul]
    have s2 : 𝒪.sk y = -(𝒪.P x).k := by rw [OrbitData.sk, eP]; change 𝒪'.ε y * _ = _; rw [ey, neg_one_mul]
    rw [s1, s2]; ring
  refine PairFrame.ofForms (isZeroOrder_mapTerm 𝒜 h).free (Or.inl (pairPt_mem_pts X (.inl z, false))) (Or.inl (pairPt_mem_pts X (.inl z, true))) (sumSmLoop (𝒪.orb x)) (asymFree Ψ₁) (asymFree Ψ₂) a1 b1
    (a2.trans (congrArg Subtype.val l1)) (b2.trans (congrArg Subtype.val l2)) (ϑ₁ := ϑ x) (ϑ₂ := ϑ y) (a3.trans (h1 x)) (b3.trans (h1 y)) (fun t => ?_) (fun t => ?_) (fun m => ?_) fun m => ?_
  · change Ψ₂.G t = Ψ₁.G (-t)
    rw [a4, b4]
    change oG 𝒜 (𝒪.P y) (𝒪.ψ y) (𝒪.sk y * t) = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * -t)
    rw [es, eP, eψ]
  · change Ψ₂.L t = Ψ₁.L (-t)
    rw [a5, b5]
    change oL 𝒜 (𝒪.P y) (𝒪.ψ y) (𝒪.sk y * t) = oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * -t)
    rw [es, eP, eψ]
  · exact congrArg (δ.δ m).δ ho.symm
  · exact SFT.Fredholm.spec_sum ((endSystem δ X.hB).lt m _) (spec_orbS (𝒪.end_ x).reeb (𝒪.isFor x) ((𝒪.end_ x).adm m))

/-- **Frames exist at the nodal pairs inside the floors.** The loop is `0`, and the frames are constant along the limits. -/
theorem exists_pairFrame_node (hl : ∀ m, (bld X.hB).IsLevel δ m) (e : FloorNode X.B) : Nonempty (PairFrameAt 𝒜 h (.inr e)) := by
  have hD : s(nodeL e, nodeR e) ∈ (endSystem δ X.hB).D := by rw [node_mk]; exact e.2
  have hu : X.B.u (nodeL e) = X.B.u (nodeR e) := h.pair _ _ hD
  have hn := isNode_nodeL e
  obtain ⟨g, l, Fr⟩ := exists_constFrame 𝒜 (X.B.u (nodeL e))
  have Fr' : LoopFrame 𝒜 (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 (fun _ => emC X.L (X.B.u (nodeR e))) (fun _ => g) fun _ => l := by rw [← hu]; exact Fr
  have c1 : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeL e) (rotChart 0 (X.𝓕.𝔅.chart (nodeL e))) 0 (X.B.a (nodeL e)) fun _ => X.B.u (nodeL e) :=
    BuildingData.IsBuilding.nodeEndAt_chart hl X.hB.finite_punct hn (nodeL_notMem e) (isHolChart_rotChart (chart_hol _) 0)
  have c2 : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeR e) (rotChart 0 (X.𝓕.𝔅.chart (nodeR e))) 0 (X.B.a (nodeR e)) fun _ => X.B.u (nodeR e) :=
    BuildingData.IsBuilding.nodeEndAt_chart hl X.hB.finite_punct ⟨Sym2.eq_swap ▸ hn.1, hn.2.symm⟩ (nodeR_notMem e) (isHolChart_rotChart (chart_hol _) 0)
  have g0 : ∀ (x : (NodedSurface.sigma X.Y).S) (m : ℕ), ∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1), |ν| ≤ (endSystem δ X.hB).w m x → ν = 0 := fun x m ν hν hm =>
    eq_zero_of_mem_specSet hν (hm.trans_lt ((endSystem δ X.hB).lt m x))
  have g1 : ∀ (x : (NodedSurface.sigma X.Y).S) (m : ℕ), ∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1), ν ∉ Ioo (-(endSystem δ X.hB).w m x) 0 := fun x m ν hν hm =>
    hm.2.ne (g0 x m ν hν (by rw [abs_of_neg hm.2]; linarith [hm.1]))
  obtain ⟨Ψ₁, a1, a2, a3, a4, a5⟩ := c1.exists_asymForm_eq 𝒜 h (Mdl.zeroLoop _) (g1 _) Fr
  obtain ⟨Ψ₂, b1, b2, b3, b4, b5⟩ := c2.exists_asymForm_eq 𝒜 h (Mdl.zeroLoop _) (g1 _) Fr'
  have n0 : negLoop (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 = (Mdl.zeroLoop (SumV (GWMemoir.StdE (n - 1)))).1 := ContinuousMap.ext fun x => neg_zero
  refine PairFrame.ofForms (isZeroOrder_mapTerm 𝒜 h).free (Or.inl (pairPt_mem_pts X (.inr e, false))) (Or.inl (pairPt_mem_pts X (.inr e, true))) (Mdl.zeroLoop _) (asymFree Ψ₁) (asymFree Ψ₂) a1 b1 a2 (b2.trans n0.symm)
    (ϑ₁ := 0) (ϑ₂ := 0) a3 b3 (fun t => ?_) (fun t => ?_) (fun m => ?_) (g0 _)
  · change Ψ₂.G t = Ψ₁.G (-t)
    rw [a4, b4]
  · change Ψ₂.L t = Ψ₁.L (-t)
    rw [a5, b5]
  · exact congrArg (δ.δ m).δ (((X.hB.orbit_none _).2 (nodeR_notMem e)).trans ((X.hB.orbit_none _).2 (nodeL_notMem e)).symm)

/-- **Frames exist at all necks of a building of all classes.** -/
theorem exists_pairFrame (hl : ∀ m, (bld X.hB).IsLevel δ m) : Nonempty (∀ j, PairFrameAt 𝒜 h j) :=
  ⟨fun j => (match j with
    | .inl z => exists_pairFrame_iface 𝒜 h hl z
    | .inr e => exists_pairFrame_node 𝒜 h hl e : Nonempty (PairFrameAt 𝒜 h j)).some⟩

/-! ## 4. The ends of the linearization at all necks -/

/-- The disc around a point with a weight is a neighbourhood. -/
theorem disc_mem_nhds {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ (endSystem δ X.hB).pts) : (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ∈ 𝓝 z := by
  have hd := X.𝓕.𝔅.isDisk X.hB hz
  have h1 := (X.𝓕.𝔅.chart z).symm.image_mem_nhds (x := 0) (hd.target (mem_closedBall_self zero_le_one)) (closedBall_mem_nhds (0 : ℂ) one_pos)
  have h2 : (X.𝓕.𝔅.chart z).symm 0 = z := by
    have h3 := (X.𝓕.𝔅.chart z).left_inv hd.hol.1
    rwa [hd.hol.2.1] at h3
  rwa [h2] at h1

variable {𝒜 h}

/-- **Cut-off functions with support in the disc.** -/
theorem exists_endCut_disc (Φ : (mapBundle 𝒜 h).free.Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 X.B.a X.B.u)) (hU : Φ.x ∈ Φ.U) (hx : Φ.x ∈ (endSystem δ X.hB).pts) :
    ∃ C : Φ.EndCut, tsupport C.χ.χ ⊆ (X.𝓕.𝔅.chart Φ.x).symm '' closedBall 0 1 := exists_endCut_nhds Φ hU (Or.inl hx) (disc_mem_nhds hx)

/-- The asymptotic operators have finite-dimensional kernels. -/
instance finiteDimensional_ker (T : ∀ j, PairFrameAt 𝒜 h j) (j) : FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (T j).S.1) := SFT.Fredholm.finiteDimensional_kerLoops (T j).S.2.1

/-- The frames at all necks satisfy `FramePairs`. -/
theorem framePairs_neck (T : ∀ j, PairFrameAt 𝒜 h j) (m : ℕ) : FramePairs (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (fun j => (T j).Φ₁) (fun j => (T j).Φ₂) m (fun _ => sumCS (stdCS (n - 1))) (fun j => (T j).S.1) (fun j => (endSystem δ X.hB).free.w m (pairPt (j, false))) :=
  PairFrame.framePairs T (fun j => pairPt_mem_free (j, false)) (fun j => pairPt_mem_free (j, true)) (fun _ _ e => congrArg Prod.fst (pairPt_injective X.hB e)) (fun _ _ e => congrArg Prod.fst (pairPt_injective X.hB e)) m

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

set_option maxHeartbeats 1600000 in
/-- **The linearized filled section at a building satisfies `SurfaceEnds` for all necks**, the pairs of the interfaces and the nodal pairs inside the floors, on the space `KSrc` with the conditions of the anchors and of the constraints. For all frames `T` at the necks (they exist, `exists_pairFrame`) there are cut-off functions with
support in the discs and extensions and restrictions with the values `EndTriple`. -/
theorem IsReadSection.exists_neck_ends (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hb : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth)
    {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (h0 : 0 ∈ U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W) (T : ∀ j, PairFrameAt 𝒜 h j) :
    ∃ (C₁ : ∀ j, (T j).Φ₁.EndCut) (C₂ : ∀ j, (T j).Φ₂.EndCut) (T₁ : ∀ j, EndTriple (T j).Φ₁ (C₁ j) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 ((framePairs_neck T 0).pos j).le) (T₂ : ∀ j, EndTriple (T j).Φ₂ (C₂ j) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 ((framePairs_neck T 0).pos j).le),
      (∀ j, tsupport (C₁ j).χ.χ ⊆ X.𝓕.𝔅.disc (pairPt (j, false))) ∧ (∀ j, tsupport (C₂ j).χ.χ ⊆ X.𝓕.𝔅.disc (pairPt (j, true))) ∧
      ∀ {ψ : ∀ j, ℝ → P (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) ((framePairs_neck T 0).pos j).le →L[ℝ] P (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) ((framePairs_neck T 0).pos j).le}, (∀ j, SeesEnds (ψ j)) →
        SurfaceEnds (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0)
          (fun j => modL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (2 + 0) ((framePairs_neck T 0).pos j).le ((framePairs_neck T 0).symm j) ((framePairs_neck T 0).smooth j)) ψ
          (fun j => secIncl X 𝒜 h ∘L (T₁ j).pairE (T₂ j)) (fun j => ((mapBundle 𝒜 h).formsFree le_rfl 0 : _ →L[ℝ] _) ∘L (T₁ j).pairF (T₂ j)) (fun j => (T₁ j).pairR (T₂ j) ∘L secRest X 𝒜 h) := by
  have hΦ := framePairs_neck T 0
  have p₁ : ∀ j, (T j).Φ₁.x ∈ (endSystem δ X.hB).pts := fun j => by rw [(T j).at₁]; exact pairPt_mem_pts X _
  have p₂ : ∀ j, (T j).Φ₂.x ∈ (endSystem δ X.hB).pts := fun j => by rw [(T j).at₂]; exact pairPt_mem_pts X _
  choose C₁ hC₁ using fun j => exists_endCut_disc (T j).Φ₁ (T j).nhd₁ (p₁ j)
  choose C₂ hC₂ using fun j => exists_endCut_disc (T j).Φ₂ (T j).nhd₂ (p₂ j)
  have hx : ∀ j j', (T j).Φ₁.x ≠ (T j').Φ₂.x := fun j j' e => by
    rw [(T j).at₁, (T j').at₂] at e
    exact Bool.false_ne_true (congrArg Prod.snd (pairPt_injective X.hB e))
  obtain ⟨T₁, T₂, hE⟩ := hf.exists_surfaceEnds hs hb hU h0 hUW hΦ hx C₁ C₂ hC₁ hC₂
  exact ⟨C₁, C₂, T₁, T₂, fun j => by have := hC₁ j; rwa [(T j).at₁] at this, fun j => by have := hC₂ j; rwa [(T j).at₂] at this, fun hψ => hE hψ⟩

end SFT.Filler
