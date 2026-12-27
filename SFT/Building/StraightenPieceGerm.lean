import SFT.Building.StraightenSplit
import SFT.Building.StraightenPieceLift

/-!
# The pieces of a glued surface as members of uniformizing families

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17.

`α_{(a, v)}` is decomposed as in `StraightenSplit` into the pieces `β_b(y)`, `y = (τ, (a, v))`: the surface `Z_b` with the structure `j(v'(y))`, glued at its nodal pairs with the constants `c(b_x(y))`. Let
`F'` be a uniformizing family of a marked surface `α'`, `χ : Z_b → S'_{o₀'}` an isomorphism onto a member, and `x⁰_i ∈ Z_b` the points with `χ(x⁰_i) = [i]`, `i` a marked point of `α'`. The marked points of
`α'` need not come from marked points of `α`.

* `IsCut.pullK`, `VaryGluing.pieceK`, `VaryGluing.pieceA`, `VaryGluing.pieceC`: the structure and the gluing parameters of the pieces, as functions of `y`; `VaryGluing.eventually_split`: `SplitGluing`
  with these data.
* **`PieceGerm`, `exists_pieceGerm`**: for `(y, ξ)` near `((τ₀, 0), ξ⁰)` there is an isomorphism `φ_{(y, ξ)}` of `β_b(y)` with the marked points `x_i(ξ)` onto the member `c(y, ξ)` of `F'`; `c` is a smooth
  function of `(y, ξ)`, and `φ` and its inverse are smooth in lifts. For `a = 0` they do not depend on `τ`.

No family of the surface `Z_b` is used: Theorem 2.19 of the memoir allows any smooth family of almost complex structures on any noded surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Structures and nodal pairs on the pieces -/

namespace IsCut

variable {X : NodalSurface 0} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → X.S} (hκ : IsCut X Z κ)

/-- `𝒟'` are the discs of `𝒟` at the nodal points of the pieces. -/
def IsDiscs (𝒟 : SmallDiskStructure X) (𝒟' : MultiDisks Z) : Prop := ∀ b x, (∀ p, (𝒟' b).chart x p = 𝒟.chart (hκ.pt b x) (κ ⟨b, p⟩)) ∧
  (∀ p, p ∈ ((𝒟' b).chart x).source ↔ κ ⟨b, p⟩ ∈ (𝒟.chart (hκ.pt b x)).source) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → κ ⟨b, (𝒟' b).pt x w⟩ = 𝒟.pt (hκ.pt b x) w

/-- The nodal pair of `X` which comes from a nodal pair of a piece. -/
def nodeMap (b : K) (e : (Z b).nodes) : X.nodes := nodeOf (hκ.pt b (exists_nodeOf e).choose)

theorem nodeMap_nodeOf (b : K) (x : nodalPts (Z b)) : hκ.nodeMap b (nodeOf x) = nodeOf (hκ.pt b x) := by
  have h := (exists_nodeOf (nodeOf x)).choose_spec
  rcases nodeOf_eq_iff.1 h with h1 | h1
  · rw [nodeMap]; exact congrArg (fun z => nodeOf (hκ.pt b z)) h1.symm
  · have h2 : nodeOf (hκ.pt b x) = nodeOf (hκ.pt b (partner (exists_nodeOf (nodeOf x)).choose)) := congrArg (fun z => nodeOf (hκ.pt b z)) h1
    rw [h2, hκ.pt_partner, nodeOf_partner, nodeMap]

/-- **The structure `k` on the pieces.** -/
def pullK (k : AlmostComplexStructure E2 X.S) (b : K) : AlmostComplexStructure E2 (Z b).S := (hκ.exists_pullJ k).choose b

theorem intertwines_pullK (k : AlmostComplexStructure E2 X.S) (b : K) (p : (Z b).S) : Intertwines (hκ.pullK k b) k (fun p => κ ⟨b, p⟩) p := (hκ.exists_pullJ k).choose_spec b p

include hκ in
theorem immersive (b : K) (p : (Z b).S) : Immersive (fun p => κ ⟨b, p⟩) p := ⟨_, ((hκ.isEmb b).mdiff p).hasMFDerivAt, (hκ.isEmb b).tm_injective p⟩

theorem pullK_self (b : K) : hκ.pullK X.j b = (Z b).j := by
  have h : ∀ p, (hκ.pullK X.j b).J p = (Z b).j.J p := fun p =>
    (hκ.intertwines_pullK X.j b p).unique ⟨_, ((hκ.isEmb b).mdiff p).hasMFDerivAt, (hκ.isEmb b).holo p⟩ (hκ.immersive b p)
  have key : ∀ k k' : AlmostComplexStructure E2 (Z b).S, k.J = k'.J → k = k' := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
  exact key _ _ (funext h)

/-- A smooth family of structures gives a smooth family on the pieces. -/
theorem smoothJ_pullK {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : W → AlmostComplexStructure E2 X.S} {w₀ : W} (h : SmoothJ k w₀) (b : K) : SmoothJ (fun w => hκ.pullK (k w) b) w₀ :=
  smoothJ_of_intertwines h fun y₀ => ⟨fun z => κ ⟨b, z.2⟩, ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun p => κ ⟨b, p⟩) (w₀, y₀) ((hκ.isEmb b).smooth y₀) contMDiffAt_snd,
    hκ.immersive b y₀, Eventually.of_forall fun z => hκ.intertwines_pullK _ b z.2⟩

theorem agreesOn_pullK {𝒟 : SmallDiskStructure X} {𝒟' : MultiDisks Z} (h : hκ.IsDiscs 𝒟 𝒟') {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) (b : K) : (𝒟' b).AgreesOn (hκ.pullK k b) :=
  hκ.agreesOn h hk (hκ.intertwines_pullK k) b

end IsCut

/-! ## 2. The data of the pieces -/

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → α.X.S}

namespace VaryGluing

variable (S : VaryGluing F B τ₀) (hκ : IsCut α.X Z κ)

open Classical in
/-- The parameter `v'(y)`, replaced by `0` if it is not in `V`. -/
def vV (y : P × F.Param) : F.𝔡.E := if S.v y ∈ F.𝔡.V then S.v y else 0

theorem vV_mem (y : P × F.Param) : S.vV y ∈ F.𝔡.V := by
  unfold vV; split_ifs with h
  exacts [h, F.𝔡.zero_mem]

/-- **The structure `j(v'(y))` on the piece `b`.** -/
def pieceK (b : K) (y : P × F.Param) : AlmostComplexStructure E2 (Z b).S := hκ.pullK (F.𝔡.j (S.vV y)) b

open Classical in
/-- **The gluing parameters `b_x(y)` at the nodal pairs of the piece `b`**, replaced by `0` if one of them is not `< 1/2`. -/
def pieceA (b : K) (y : P × F.Param) : GluingPar (Z b) := if h : ∀ e, ‖S.b y (hκ.nodeMap b e)‖ < 1 / 2 then ⟨fun e => S.b y (hκ.nodeMap b e), h⟩ else ⟨fun _ => 0, fun _ => by simp⟩

/-- The gluing constants `c(b_x(y))` at the nodal pairs of the piece `b`. -/
def pieceC (b : K) (y : P × F.Param) : PlumbingPar (Z b) := GluingProfile.exponential.par (S.pieceA hκ b y)

variable {𝒟' : MultiDisks Z} (hd : hκ.IsDiscs F.𝒟 𝒟')

include hd in
theorem agreesOn_pieceK (b : K) (y : P × F.Param) : (𝒟' b).AgreesOn (S.pieceK hκ b y) := hκ.agreesOn_pullK hd (F.agrees _ (S.vV_mem y)) b

theorem eventually_vV : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), S.vV y = S.v y := S.mem.mono fun _ h => if_pos h.2

theorem b_zero : S.b (τ₀, 0) = 0 := (S.ident.self_of_nhds rfl).1

theorem v_zero : S.v (τ₀, 0) = 0 := (S.ident.self_of_nhds rfl).2

theorem eventually_pieceA : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ b, (S.pieceA hκ b y).1 = fun e => S.b y (hκ.nodeMap b e) := by
  have h1 : ContinuousAt S.b (τ₀, 0) := (contDiffAt_fst.comp _ S.smooth.self_of_nhds).continuousAt
  have h2 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖S.b y e‖ < 1 / 2 := eventually_all.2 fun e => by
    refine (((continuousAt_pi.1 h1) e).norm).eventually (gt_mem_nhds ?_)
    change ‖S.b (τ₀, 0) e‖ < 1 / 2
    rw [S.b_zero]; simp
  filter_upwards [h2] with y hy b
  exact congrArg Subtype.val (dif_pos fun e => hy (hκ.nodeMap b e))

theorem eventually_pieceC : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ b x, (S.pieceC hκ b y).at' x = S.cst y (nodeOf (hκ.pt b x)) := by
  filter_upwards [S.eventually_pieceA hκ] with y hy b x
  change gluingConst ((S.pieceA hκ b y).1 (nodeOf x)) = gluingConst _
  rw [hy]
  exact congrArg (fun e => gluingConst (S.b y e)) (hκ.nodeMap_nodeOf b x)

theorem eventually_pieceK : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ b p, Intertwines (S.pieceK hκ b y) (F.𝔡.j (S.v y)) (fun p => κ ⟨b, p⟩) p := by
  filter_upwards [S.eventually_vV] with y hy b p
  rw [← hy]; exact hκ.intertwines_pullK _ b p

/-- **The decomposition of `α_{(a, v)}` with these data**, for every small radius `r`. -/
theorem eventually_split (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) {r : ℝ} (hr : 0 < r) (hrS : r ≤ S.r) :
    ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), Nonempty (SplitGluing S hκ 𝒟' r y (fun b => S.pieceC hκ b y) (fun b => S.pieceK hκ b y) fun b => S.agreesOn_pieceK hκ hd b y) := by
  filter_upwards [S.exists_split hκ hB hd hr hrS, S.eventually_pieceC hκ, S.eventually_pieceK hκ] with y h1 h2 h3
  exact (h1 (fun b => S.pieceC hκ b y) (fun b => S.pieceK hκ b y) h2 h3).2

/-- **For `a = 0` the data of the pieces do not depend on `τ`.** -/
theorem eventually_ident : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ b, S.pieceA hκ b y = ⟨fun _ => 0, fun _ => by simp⟩ ∧ S.pieceK hκ b y = hκ.pullK (F.𝔡.j y.2.2) b := by
  filter_upwards [S.eventually_vV, S.eventually_pieceA hκ, S.ident] with y h1 h2 h3 h0 b
  obtain ⟨h4, h5⟩ := h3 h0
  refine ⟨Subtype.ext ((h2 b).trans (by rw [h4]; rfl)), ?_⟩
  rw [pieceK, h1, h5]

/-- At the base point the piece is `Z_b`. -/
theorem pieceK_base (b : K) : S.pieceK hκ b (τ₀, 0) = (Z b).j := by
  rw [pieceK, S.eventually_vV.self_of_nhds, S.v_zero, F.𝔡.j_zero, hκ.pullK_self]

theorem pieceC_base (b : K) (x : nodalPts (Z b)) : (S.pieceC hκ b (τ₀, 0)).at' x = 0 := by
  rw [(S.eventually_pieceC hκ).self_of_nhds, cst, S.b_zero]
  exact gluingConst_zero

/-- The structures on the piece form a smooth family along smooth functions `y(w)`. -/
theorem smoothJ_pieceK (b : K) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {y : W → P × F.Param} {w : W} (h : ContDiffAt ℝ ∞ (fun w => S.vV (y w)) w) : SmoothJ (fun w => S.pieceK hκ b (y w)) w :=
  hκ.smoothJ_pullK (SmoothFamilyAt.comp (τ := fun w => S.vV (y w)) (F.𝔡.smooth _ (S.vV_mem (y w))) h) b

end VaryGluing

attribute [irreducible] VaryGluing.vV VaryGluing.pieceK VaryGluing.pieceA IsCut.pullK IsCut.nodeMap

/-! ## 3. The parameters with marked points -/

/-- The map `f` is an isomorphism of noded Riemann surfaces. -/
def IsIsoMap (X Y : NodalSurface 0) (f : X.S → Y.S) : Prop := ∃ Φ : X.Iso Y, ∀ ζ, Φ.φ ζ = f ζ

/-- The points with the coordinates `ξ_i` in the charts at `x_i`. -/
def ptsOf {M J : Type} [TopologicalSpace M] [ChartedSpace E2 M] (x : J → M) (ξ : J → E2) (i : J) : M := (chartAt E2 (x i)).symm (ξ i)

/-- The coordinates of the points `x_i`. -/
def ptsZero {M J : Type} [TopologicalSpace M] [ChartedSpace E2 M] (x : J → M) (i : J) : E2 := chartAt E2 (x i) (x i)

theorem ptsOf_zero {M J : Type} [TopologicalSpace M] [ChartedSpace E2 M] (x : J → M) : ptsOf x (ptsZero x) = x := funext fun i => (chartAt E2 (x i)).left_inv (mem_chart_source E2 _)

section Germ

variable (S : VaryGluing F B τ₀) (hκ : IsCut α.X Z κ) {𝒟' : MultiDisks Z} (hd : hκ.IsDiscs F.𝒟 𝒟') {b : K} {J : Type}

/-- The parameters `(y, ξ)`. -/
abbrev PieceW (F : LocalFamily α) (P J : Type) : Type := (P × F.Param) × (J → E2)

/-- The base point `((τ₀, 0), ξ⁰)`. -/
def pieceBase (F : LocalFamily α) (τ₀ : P) (x₀ : J → (Z b).S) : PieceW F P J := ((τ₀, 0), ptsZero x₀)

/-- **The piece `β_b(y)` with the marked points `x_i(ξ)`**, as a parameter in the sense of Theorem 2.19. -/
def VaryGluing.piecePar (x₀ : J → (Z b).S) (w : PieceW F P J) : DomainPar (𝒟' b) J := (S.pieceA hκ b w.1, ⟨S.pieceK hκ b w.1, S.agreesOn_pieceK hκ hd b w.1⟩, ptsOf x₀ w.2)

/-- The data are smooth functions of `(y, ξ)`. -/
theorem VaryGluing.eventually_smoothInto [Fintype J] (x₀ : J → (Z b).S) : ∀ᶠ w in 𝓝 (pieceBase F τ₀ x₀), SmoothInto (S.piecePar hκ hd x₀) w := by
  have t1 : Tendsto (fun w : PieceW F P J => w.1) (𝓝 (pieceBase F τ₀ x₀)) (𝓝 (τ₀, 0)) := continuousAt_fst
  have a2 : ∀ᶠ w : PieceW F P J in 𝓝 (pieceBase F τ₀ x₀), ∀ i, w.2 i ∈ (chartAt E2 (x₀ i)).target := eventually_all.2 fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually ((chartAt E2 (x₀ i)).open_target.mem_nhds (mem_chart_target E2 (x₀ i)))
  filter_upwards [t1.eventually S.smooth, t1.eventually (S.eventually_pieceA hκ).eventually_nhds, t1.eventually S.eventually_vV.eventually_nhds, t1.eventually S.mem, a2] with w b1 b2 b3 b4 b5
  have t2 : ContinuousAt (fun w : PieceW F P J => w.1) w := continuousAt_fst
  refine ⟨?_, ?_, fun i => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun w : PieceW F P J => S.b w.1) w := ContDiffAt.comp (g := S.b) (f := fun w : PieceW F P J => w.1) w (contDiffAt_fst.comp _ b1) contDiffAt_fst
    refine ContDiffAt.congr_of_eventuallyEq (f := fun (w : PieceW F P J) e => S.b w.1 (hκ.nodeMap b e)) (contDiffAt_pi.2 fun e => contDiffAt_pi.1 h1 _) ?_
    exact (t2.eventually b2).mono fun w h => h b
  · have h1 : ContDiffAt ℝ ∞ (fun w : PieceW F P J => S.vV w.1) w := by
      refine ContDiffAt.congr_of_eventuallyEq (f := fun w : PieceW F P J => S.v w.1) ?_ (t2.eventually b3)
      exact ContDiffAt.comp (g := S.v) (f := fun w : PieceW F P J => w.1) w (contDiffAt_snd.comp _ b1) contDiffAt_fst
    exact S.smoothJ_pieceK hκ b (y := fun w : PieceW F P J => w.1) h1
  · have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 (x₀ i)).symm (w.2 i) := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := x₀ i)).contMDiffAt
      ((chartAt E2 (x₀ i)).open_target.mem_nhds (b5 i))
    have h4 : ContDiff ℝ ∞ fun w : PieceW F P J => w.2 i := (contDiff_pi.1 contDiff_id i).comp contDiff_snd
    exact ContMDiffAt.comp w h3 h4.contMDiff.contMDiffAt

/-- **For `a = 0` the parameters do not depend on `τ`.** -/
theorem VaryGluing.piecePar_congr [Fintype J] (x₀ : J → (Z b).S) : ∃ N ∈ 𝓝 (pieceBase F τ₀ x₀), ∀ w ∈ N, ∀ w' ∈ N, w.1.2.1 = 0 → w.1.2 = w'.1.2 → w.2 = w'.2 → S.piecePar hκ hd x₀ w = S.piecePar hκ hd x₀ w' := by
  have t1 : Tendsto (fun w : PieceW F P J => w.1) (𝓝 (pieceBase F τ₀ x₀)) (𝓝 (τ₀, 0)) := continuousAt_fst
  refine ⟨_, t1.eventually (S.eventually_ident hκ), fun w hw w' hw' h0 h1 h2 => ?_⟩
  obtain ⟨a1, a2⟩ := hw h0 b
  obtain ⟨a3, a4⟩ := hw' (h1 ▸ h0) b
  refine Prod.ext (a1.trans a3.symm) (Prod.ext (Subtype.ext ?_) ?_)
  · exact a2.trans ((congrArg (fun q : F.Param => hκ.pullK (F.𝔡.j q.2) b) h1).trans a4.symm)
  · exact congrArg (ptsOf x₀) h2

/-! ## 4. The germ -/

variable {L' : Type} {α' : MarkedSurface L'} (F' : LocalFamily α') {o₀' : F'.O} (χ : (Z b).Iso (F'.surf .exponential o₀').X) (x₀ : α'.marks → (Z b).S)

/-- **The isomorphisms of the pieces `β_b(y)` with the marked points `x_i(ξ)` onto members of the family `F'`.** -/
structure PieceGerm [Fintype α'.marks] where
  /-- **the parameter of the member** -/
  c : PieceW F P α'.marks → F'.O
  /-- the isomorphisms -/
  φ : ∀ w : PieceW F P α'.marks, (𝒟' b).Glued (S.pieceC hκ b w.1) → F'.𝒟.Glued (F'.c .exponential (c w))
  /-- the inverse isomorphisms -/
  inv : ∀ w : PieceW F P α'.marks, F'.𝒟.Glued (F'.c .exponential (c w)) → (𝒟' b).Glued (S.pieceC hκ b w.1)
  /-- **the parameter is a smooth function of `(y, ξ)`** -/
  smooth : ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), ContDiffAt ℝ ∞ (fun w => (c w).1) w
  /-- isomorphisms of noded Riemann surfaces -/
  iso : ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), IsIsoMap ((𝒟' b).glueC (S.pieceC hκ b w.1) (S.pieceK hκ b w.1) (S.agreesOn_pieceK hκ hd b w.1)) (F'.surf .exponential (c w)).X (φ w)
  inv_apply : ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), LeftInverse (inv w) (φ w) ∧ RightInverse (inv w) (φ w)
  /-- the point `x_i(ξ)` goes to the marked point `i` -/
  mark : ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), ∀ i, φ w ((𝒟' b).proj (S.pieceC hκ b w.1) (ptsOf x₀ w.2 i)) = F'.𝒟.proj (F'.c .exponential (c w)) i.1
  start : c (pieceBase F τ₀ x₀) = o₀'
  /-- at the base point the isomorphism is `χ` -/
  start_φ : ∀ p, ∀ q ∈ F'.𝒟.dom (F'.c .exponential o₀'), χ.φ p = F'.𝒟.proj (F'.c .exponential o₀') q →
    φ (pieceBase F τ₀ x₀) ((𝒟' b).proj (S.pieceC hκ b (τ₀, 0)) p) = F'.𝒟.proj (F'.c .exponential (c (pieceBase F τ₀ x₀))) q
  /-- **the isomorphisms and their inverses are smooth in lifts**, also near the nodal points -/
  smoothIso : ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), SmoothIsoAt (𝒟' b) F'.𝒟 id (fun w : PieceW F P α'.marks => S.pieceA hκ b w.1) (fun w => F'.a (c w)) φ inv w
  /-- for equal data of the pieces the isomorphisms are equal -/
  congr : ∀ w w' : PieceW F P α'.marks, S.piecePar hκ hd x₀ w = S.piecePar hκ hd x₀ w' → c w = c w' ∧ ∀ (p : (Z b).S) (q : α'.X.S), (𝒟' b).proj (S.pieceC hκ b w.1) p = inv w (F'.𝒟.proj (F'.c .exponential (c w)) q) →
    (𝒟' b).proj (S.pieceC hκ b w'.1) p = inv w' (F'.𝒟.proj (F'.c .exponential (c w')) q)

/-- `x⁰_i` are the points of `Z_b` over the marked points of `α'`; they are not nodal. -/
structure IsPieceStart : Prop where
  not_nodal : ∀ i, x₀ i ∉ nodalPts (Z b)
  apply : ∀ i, χ.φ (x₀ i) = F'.𝒟.proj (F'.c .exponential o₀') i.1

/-- Such points exist. -/
theorem exists_isPieceStart (hα : α'.Admissible) : ∃ x₀, IsPieceStart F' χ x₀ := by
  refine ⟨fun i => χ.φ.symm (F'.𝒟.proj (F'.c .exponential o₀') i.1), fun i h => ?_, fun i => χ.φ.apply_symm_apply _⟩
  have h1 := (nodalMap χ ⟨_, h⟩).2
  rw [nodalMap_coe] at h1
  have h2 : F'.𝒟.proj (F'.c .exponential o₀') i.1 ∈ nodalPts (F'.surf .exponential o₀').X := by
    have h3 := χ.φ.apply_symm_apply (F'.𝒟.proj (F'.c .exponential o₀') i.1)
    exact h3 ▸ h1
  obtain ⟨z, h0, hz⟩ := (mem_nodalPts_glueC (F'.agreesOn o₀')).1 h2
  have h4 := (proj_nodal_eq_iff h0 (F'.marks_dom .exponential o₀' i.2)).1 hz
  exact disjoint_left.1 hα.off_nodes i.2 (h4 ▸ z.2)

/-- **Theorem 2.19 for an isomorphism of the surface without gluing.** `t₀` is a parameter with gluing parameters `0` and the structure of `X`; `χ` maps its points to the marked points. -/
theorem exists_germ_of_iso [Finite α'.marks] {F' : LocalFamily α'} (h' : IsUniformizing .exponential F') {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {o₀' : F'.O} (χ : X.Iso (F'.surf .exponential o₀').X) {t₀ : DomainPar 𝒟 α'.marks}
    (hz : GluingProfile.exponential.par t₀.1 = 0) (hk : t₀.2.1.1 = X.j) (hn : ∀ i, t₀.2.2 i ∉ nodalPts X) (ha : ∀ i, χ.φ (t₀.2.2 i) = F'.𝒟.proj (F'.c .exponential o₀') i.1) :
    ∃ (μ : DomainPar 𝒟 α'.marks → F'.O) (φ : ∀ t : DomainPar 𝒟 α'.marks, 𝒟.Glued (GluingProfile.exponential.par t.1) → F'.𝒟.Glued (F'.c .exponential (μ t))), μ t₀ = o₀' ∧
      (∀ p, ∀ q ∈ F'.𝒟.dom (F'.c .exponential o₀'), χ.φ p = F'.𝒟.proj (F'.c .exponential o₀') q → φ t₀ (𝒟.proj (GluingProfile.exponential.par t₀.1) p) = F'.𝒟.proj (F'.c .exponential (μ t₀)) q) ∧
      (∀ᶠ t in 𝓝 t₀, IsSmoothGermAt .exponential (markLabel α') F' μ φ t) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ i, φ t (𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) = F'.𝒟.proj (F'.c .exponential (μ t)) i.1 := by
  have hdom : ∀ p : X.S, p ∈ 𝒟.dom (GluingProfile.exponential.par t₀.1) := fun p x hx => absurd (by rw [hz]; rfl) hx
  have hiso : ∃ e : X.Iso (domSurf .exponential (markLabel α') t₀).X, ∀ p, e.φ p = 𝒟.proj (GluingProfile.exponential.par t₀.1) p := by
    have key : ∀ (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) (a : PlumbingPar X), k = X.j → a = 0 → ∃ e : X.Iso (𝒟.glueC a k hk), ∀ p, e.φ p = 𝒟.proj a p := by
      rintro _ hk _ rfl rfl; exact ⟨glueZeroIso hk, fun _ => rfl⟩
    exact key _ _ _ hk hz
  obtain ⟨e, he⟩ := hiso
  let ψ : (domSurf .exponential (markLabel α') t₀).X.Iso (F'.surf .exponential o₀').X := e.symm.trans χ
  have hψ : ∀ p, ψ.φ (𝒟.proj (GluingProfile.exponential.par t₀.1) p) = χ.φ p := fun p => congrArg χ.φ ((congrArg e.symm.φ (he p).symm).trans (e.symm_apply_apply p))
  have hg : GoodPoints .exponential t₀ := ⟨fun i => hdom _, hn, fun i j hij =>
    Subtype.ext (MarkedSurface.injOn_marks (c := F'.c .exponential o₀') F'.off_marks i.2 j.2 ((ha i).symm.trans (((hψ _).symm.trans ((congrArg ψ.φ hij).trans (hψ _))).trans (ha j))))⟩
  have hm : ∀ l, ψ.φ '' (𝒟.proj (GluingProfile.exponential.par t₀.1) '' (t₀.2.2 '' {i | markLabel α' i = l})) = F'.𝒟.proj (F'.c .exponential o₀') '' α'.P l := fun l => by
    rw [← image_markLabel h'.adm l]
    exact image_three fun i _ => (hψ _).trans (ha i)
  obtain ⟨μ, φ, h1, h2, h3⟩ := theorem_2_19 L' _ _ h' X 𝒟 α'.marks (markLabel α') t₀ hg o₀' ⟨ψ, hm⟩
  exact ⟨μ, φ, h1, fun p q hq h => h2 _ q hq ((hψ p).trans h), h3, apply_point_of_germ h3 hg fun i => h2 _ i.1 (F'.marks_dom .exponential _ i.2) ((hψ _).trans (ha i))⟩

theorem eventually_inverse {F' : LocalFamily α'} {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {μ : DomainPar 𝒟 α'.marks → F'.O}
    {φ : ∀ t : DomainPar 𝒟 α'.marks, 𝒟.Glued (GluingProfile.exponential.par t.1) → F'.𝒟.Glued (F'.c .exponential (μ t))} {t₀ : DomainPar 𝒟 α'.marks}
    (h : ∀ᶠ t in 𝓝 t₀, IsSmoothGermAt .exponential (markLabel α') F' μ φ t) : ∀ᶠ t in 𝓝 t₀, LeftInverse (invFam φ t) (φ t) ∧ RightInverse (invFam φ t) (φ t) :=
  h.mono fun _ h => leftInverse_invFam_of_iso h

/-- **The pieces are members of the family `F'`**, for all `(y, ξ)` near `((τ₀, 0), ξ⁰)`, if `F'` is uniformizing. -/
theorem exists_pieceGerm [Fintype α'.marks] (h' : IsUniformizing .exponential F') (hx : IsPieceStart F' χ x₀) : Nonempty (PieceGerm S hκ hd F' χ x₀) := by
  have hsm := S.eventually_smoothInto hκ hd x₀
  have ht : Tendsto (S.piecePar hκ hd x₀) (𝓝 (pieceBase F τ₀ x₀)) (𝓝 (S.piecePar hκ hd x₀ (pieceBase F τ₀ x₀))) := hsm.self_of_nhds.continuousAt
  have hpt : (S.piecePar hκ hd x₀ (pieceBase F τ₀ x₀)).2.2 = x₀ := ptsOf_zero x₀
  obtain ⟨μ, φ, h1, h2, h3, h4⟩ := exists_germ_of_iso h' χ (t₀ := S.piecePar hκ hd x₀ (pieceBase F τ₀ x₀)) (PlumbingPar.ext' (S.pieceC_base hκ b)) (S.pieceK_base hκ b)
    (fun i => by rw [hpt]; exact hx.not_nodal i) fun i => by rw [hpt]; exact hx.apply i
  have a1 := ht.eventually h3
  have a2 := ht.eventually h3.eventually_nhds
  have a3 := ht.eventually (eventually_inverse h3)
  exact ⟨{
    c := fun w => μ (S.piecePar hκ hd x₀ w)
    φ := fun w => φ (S.piecePar hκ hd x₀ w)
    inv := fun w => invFam φ (S.piecePar hκ hd x₀ w)
    smooth := by filter_upwards [hsm, a1] with w b1 b2 using (b2.smooth _ _ w rfl b1).1
    iso := a1.mono fun w b1 => b1.iso.elim fun Φ hΦ => ⟨Φ.1, hΦ⟩
    inv_apply := a3
    mark := ht.eventually h4
    start := h1
    start_φ := h2
    smoothIso := by filter_upwards [hsm.eventually_nhds, a2] with w b1 b2 using IsSmoothGermAt.smoothIsoAt b2 rfl b1
    congr := fun w w' h => by
      have key : ∀ t t' : DomainPar (𝒟' b) α'.marks, t = t' → μ t = μ t' ∧ ∀ (p : (Z b).S) (q : α'.X.S),
          (𝒟' b).proj (GluingProfile.exponential.par t.1) p = invFam φ t (F'.𝒟.proj (F'.c .exponential (μ t)) q) →
          (𝒟' b).proj (GluingProfile.exponential.par t'.1) p = invFam φ t' (F'.𝒟.proj (F'.c .exponential (μ t')) q) := by
        rintro t _ rfl; exact ⟨rfl, fun _ _ h => h⟩
      exact key _ _ h }⟩

/-- **For `a = 0` the parameter `c(y, ξ)` does not depend on `τ`.** -/
theorem PieceGerm.eventually_congr [Fintype α'.marks] {S : VaryGluing F B τ₀} {hκ : IsCut α.X Z κ} {hd : hκ.IsDiscs F.𝒟 𝒟'} {F' : LocalFamily α'} {o₀' : F'.O} {χ : (Z b).Iso (F'.surf .exponential o₀').X} {x₀ : α'.marks → (Z b).S}
    (G : PieceGerm S hκ hd F' χ x₀) : ∃ N ∈ 𝓝 (pieceBase F τ₀ x₀), ∀ w ∈ N, ∀ w' ∈ N, w.1.2.1 = 0 → w.1.2 = w'.1.2 → w.2 = w'.2 → G.c w = G.c w' := by
  obtain ⟨N, h1, h2⟩ := S.piecePar_congr hκ hd x₀
  exact ⟨N, h1, fun w hw w' hw' a1 a2 a3 => (G.congr _ _ (h2 w hw w' hw' a1 a2 a3)).1⟩

end Germ

end SFT
