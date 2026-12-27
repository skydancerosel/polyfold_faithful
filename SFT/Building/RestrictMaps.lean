import SFT.Building.PiecesAgree
import SFT.Building.MapSpaceGroup
import SFT.Building.EndLocalization
import SFT.Building.EndConstants

/-!
# Restriction of maps along an embedding of the domain

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8.1.

`E : S_C → S_B` is a holomorphic open embedding of the domain of a building `C` into the domain of a building `B`, under which punctures, special points, orbits and maps correspond. The inclusion of a union of floors, and the inclusion of a building from
which floors of trivial cylinders were removed, are examples. An interface pair of `C` need not be an interface pair of `B`: it may be a chain of interface pairs which are joined by trivial cylinders.

* `EndSystem.EmbCompat.exists_compOp`: composition with an embedding is an sc-operator.
* **`BuildingData.IsRestr C B E`**, `DiscRestr`, `LoopRestr`: the data.
* `resPar κ`, **`resZ κ`**: the restriction `ZSp B → ZSp C`, for integers `κ` at the interface pairs of `C`.
* **`mapOf_resZ`**: the map of `resZ κ v` is the map of `v` composed with `E`. **`isScSmooth_resZ`**. `angleOf_resZ`: the angles at the interface pairs of `B`.
* **`exists_isCenter_resZ`**: for suitable `κ`, with `κ = 0` at the interface pairs of `B`, the centre is mapped to the centre.

At an interface pair of `C` with covering number `k`, which is not one of `B`, the maps determine the parameter `ϑ` only modulo `1/k`. Here it is normalized at the centre. It is not claimed that it gives the composed angle of the chain at other points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Composition with an embedding -/

namespace EndSystem

variable {X Y : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}

/-- The points with weights on `Y` are those of `X` in the image of the embedding `ι`, and the pairs of `Y` are pairs of `X`. -/
structure EmbCompat (ι : Y.S → X.S) (W' : EndSystem Y) (W : EndSystem X) : Prop where
  emb : NodedSurface.IsEmb (X := X) (Y := Y) ι
  Γ : ∀ y ∈ W'.Γ, ι y ∈ W.Γ
  D : ∀ x y, s(x, y) ∈ W'.D → s(ι x, ι y) ∈ W.D
  pts : ∀ y, ι y ∈ W.pts → y ∈ W'.pts
  w : ∀ m, ∀ y ∈ W'.pts, W'.w m y = W.w m (ι y)

namespace EmbCompat

variable {ι : Y.S → X.S} {W' : EndSystem Y} {W : EndSystem X} (h : EmbCompat ι W' W)
include h

theorem mem_pts {y : Y.S} (hy : y ∈ W'.pts) : ι y ∈ W.pts := by
  rcases hy with hy | ⟨p, hp, hy⟩
  · exact Or.inl (h.Γ y hy)
  · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hy
    exact Or.inr ⟨_, h.D y z hp, Sym2.mem_mk_left _ _⟩

theorem comp_mem {f : X.S → F} (hf : f ∈ W.maps F ℓ hℓ m) : (fun y => f (ι y)) ∈ W'.maps F ℓ hℓ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨h1.comp h.emb.continuous, fun y hy => h2 _ (h.Γ y hy), fun x y hxy => h3 _ _ (h.D x y hxy), fun y hy => ?_, fun y hy => ?_⟩
  · rw [h.w m y hy]; exact h.emb.isClassNear_iff.2 (h4 _ (h.mem_pts hy))
  · exact (h.emb.isHlocNear_iff (Eventually.of_forall fun _ => h1.continuousAt)).2 (h5 _ fun h6 => hy (h.pts y h6))

/-- **Composition with an embedding** is an sc-operator. -/
theorem exists_compOp (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (W'.sp F ℓ hℓ), ∀ m v y, W'.ev F hℓ m y (T m v) = W.ev F hℓ m (ι y) v := by
  obtain ⟨T, hT⟩ := exists_opTo (E := W.sp F ℓ hℓ) (W := W') (hℓ := hℓ) (fun y => W.ev F hℓ 0 (ι y)) fun m v => by
    simp only [ev_toBase]; exact h.comp_mem (ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, ev_toBase]⟩

end EmbCompat

end EndSystem

/-! ## 2. The data -/

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The building `C` lies in `B` by the embedding `e` of its domain**: punctures, marked and special points, orbits and maps correspond, and the nodal pairs inside the floors of `C` are such pairs of `B`. An interface pair of `C` need not be one of `B`; if it is,
the angles correspond. -/
structure BuildingData.IsRestr {Y X : NodedSurface} (C : BuildingData H Y) (B : BuildingData H X) (e : Y.S → X.S) : Prop where
  emb : NodedSurface.IsEmb (X := X) (Y := Y) e
  posAll : ∀ y, e y ∈ B.posAll ↔ y ∈ C.posAll
  negAll : ∀ y, e y ∈ B.negAll ↔ y ∈ C.negAll
  mark : ∀ y, e y ∈ B.mark ↔ y ∈ C.mark
  special : ∀ y, e y ∈ B.special ↔ y ∈ C.special
  node : ∀ y y', C.IsNode y y' → B.IsNode (e y) (e y')
  orbit : ∀ y, C.orbit y = B.orbit (e y)
  a : ∀ y, C.a y = B.a (e y)
  u : ∀ y, C.u y = B.u (e y)
  angle : ∀ y y', C.IsIface y y' → B.IsIface (e y) (e y') → C.angle y y' = Prod.map (tm Y X e y) (tm Y X e y') ⁻¹' B.angle (e y) (e y')

/-- Parts which agree. -/
theorem BuildingData.Agree.isRestr {Y X : NodedSurface} {C : BuildingData H Y} {B : BuildingData H X} {e : Y.S → X.S} {s : ℕ} (h : BuildingData.Agree e C B s) (hf : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x) :
    C.IsRestr B e where
  emb := h.emb
  posAll := h.pos
  negAll := h.neg
  mark := h.mark
  special y := by
    refine ⟨fun h1 => ?_, fun h1 => ((h.image_special hf y).subset ⟨y, ⟨h1, mem_connectedComponent⟩, rfl⟩).1⟩
    obtain ⟨z, hz, h2⟩ := (h.image_special hf y).superset ⟨h1, mem_connectedComponent⟩
    exact h.emb.injective h2 ▸ hz.1
  node y y' h1 := ⟨(h.nodes _ _).2 h1.1, by rw [h.floor, h.floor, h1.2]⟩
  orbit := h.orbit
  a := h.a
  u := h.u
  angle y y' _ _ := h.angle y y'

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {N : ℕ}

/-- **The discs of `𝔅'` are those of `𝔅`.** -/
def DiscRestr (𝔅' : BuildingDisks C) (𝔅 : BuildingDisks B) (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) : Prop :=
  ∀ y ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts, ∀ w ∈ closedBall (0 : ℂ) 1, e ((𝔅'.chart y).symm w) = (𝔅.chart (e y)).symm w

/-- **The parametrizations of the orbits are those of `B`.** -/
structure LoopRestr (L' : BaseLoops C N) (L : BaseLoops B N) (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) : Prop where
  emb : L'.emb = L.emb
  γ : ∀ y, L'.γ y = L.γ (e y)

/-- The parametrizations `L ∘ e` for `C`, if `L` depends only on the orbit. -/
def BaseLoops.restr {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (L : BaseLoops B N) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (hR : C.IsRestr B e) (hC : C.IsBuilding k δ₁) : BaseLoops C N where
  emb := L.emb
  smooth := L.smooth
  embedding := L.embedding
  immersion := L.immersion
  γ y := L.γ (e y)
  mem y P h := L.mem _ P ((hR.orbit y).symm.trans h)
  iface y y' h := hL _ _ ((hR.orbit y).symm.trans ((hC.orbit_iface y y' h).trans (hR.orbit y'))) (by
    obtain ⟨P, hP⟩ := hC.exists_orbit (z := y) (Or.inl (Or.inr ⟨y', h⟩))
    rw [← hR.orbit, hP]; rfl)

theorem BaseLoops.loopRestr {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (L : BaseLoops B N) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (hR : C.IsRestr B e) (hC : C.IsBuilding k δ₁) :
    LoopRestr (L.restr hL hR hC) L e := ⟨rfl, fun _ => rfl⟩

/-! ## 3. Punctures and nodal points -/

namespace BuildingData.IsRestr

variable (hR : C.IsRestr B e)
include hR

theorem punct (y : (NodedSurface.sigma Y').S) : e y ∈ B.punct ↔ y ∈ C.punct := or_congr (hR.posAll y) (hR.negAll y)

section Building

variable {k k' : ℕ} {δ₁ δ₂ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (hB : B.IsBuilding k' δ₂)

include hC in
theorem mem_ends {y : (NodedSurface.sigma Y').S} (hy : y ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts) : e y ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := by
  by_cases h : y ∈ C.punct
  · exact Or.inl ((hR.punct y).2 h)
  · obtain ⟨p, hp, hy⟩ := hy.resolve_left h
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hy
    exact Or.inr ⟨_, (hR.node _ _ ⟨hp, (notMem_punct_of_node hC hp h).2⟩).1, Sym2.mem_mk_left _ _⟩

include hB in
theorem of_mem_ends {y : (NodedSurface.sigma Y').S} (hy : e y ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : y ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts := by
  by_cases h : y ∈ C.punct
  · exact Or.inl h
  · have h1 : e y ∈ (NodedSurface.sigma Y).nodalPts := hy.resolve_left fun h1 => h ((hR.punct y).1 h1)
    rcases (hR.special y).1 (Or.inr h1) with ((h2 | h2) | h2) | h2
    · exact absurd (Or.inr (Or.inl h2)) h
    · exact absurd h1 (disjoint_left.1 hB.free_nodal (Or.inl (Or.inr ((hR.mark y).2 h2))))
    · exact absurd (Or.inl (Or.inl h2)) h
    · exact Or.inr h2

end Building

/-- The weights correspond. -/
theorem embCompat {δ : WeightSequence J} (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ) : EndSystem.EmbCompat e (endSystem δ hC) (endSystem δ hB) where
  emb := hR.emb
  Γ y hy := (hR.punct y).2 hy
  D x y h := by
    have h1 : x ∉ C.punct := h.2 x (Sym2.mem_mk_left _ _)
    refine ⟨(hR.node _ _ ⟨h.1, (notMem_punct_of_node hC h.1 h1).2⟩).1, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact fun h2 => h1 ((hR.punct x).1 h2)
    · exact fun h2 => h.2 y (Sym2.mem_mk_right _ _) ((hR.punct y).1 h2)
  pts y hy := (mem_pts_iff hC).2 (hR.of_mem_ends hB ((mem_pts_iff hB).1 hy))
  w m y _ := congrArg (δ.δ m).δ (hR.orbit y)

end BuildingData.IsRestr

/-! ## 4. The change of the parameters -/

/-- The sign of an end is `1` at the positive punctures and `-1` at the negative ones. -/
theorem PEnd.sgn_cases {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₁) : ∀ a : PEnd B, (a.pt ∈ B.posAll ∧ a.sgn = 1) ∨ (a.pt ∉ B.posAll ∧ a.sgn = -1)
  | .inl z => Or.inl ⟨Or.inr ⟨_, z.2⟩, rfl⟩
  | .inr (.inl z) => Or.inr ⟨fun h => disjoint_left.1 hB.disjoint_punct h (Or.inr ⟨_, z.2⟩), rfl⟩
  | .inr (.inr z) => by
    by_cases h : z.1 ∈ B.pos
    · exact Or.inl ⟨Or.inl h, if_pos h⟩
    · exact Or.inr ⟨fun h1 => disjoint_left.1 hB.disjoint_punct h1 (Or.inl (z.2.resolve_right h)), if_neg h⟩

namespace BuildingData.IsRestr

variable (hR : C.IsRestr B e)

/-- The end of `B` which corresponds to an end of `C`. -/
def pEnd (a : PEnd C) : PEnd B := (PEnd.exists_pt ((hR.punct a.pt).2 a.pt_mem)).choose

theorem pt_pEnd (a : PEnd C) : (hR.pEnd a).pt = e a.pt := (PEnd.exists_pt ((hR.punct a.pt).2 a.pt_mem)).choose_spec

theorem sgn_pEnd {k k' : ℕ} {δ₁ δ₂ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (hB : B.IsBuilding k' δ₂) (a : PEnd C) : (hR.pEnd a).sgn = a.sgn := by
  have h1 : (hR.pEnd a).pt ∈ B.posAll ↔ a.pt ∈ C.posAll := by rw [hR.pt_pEnd]; exact hR.posAll _
  rcases PEnd.sgn_cases hB (hR.pEnd a) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases PEnd.sgn_cases hC a with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [h3, h5]
  · exact absurd (h1.1 h2) h4
  · exact absurd (h1.2 h4) h2
  · rw [h3, h5]

/-- **The change of the parameters**: `(c, m)` at an end of `C` are those of `B`, and `k ϑ` at an interface pair is the difference of the phases at its two ends, plus an integer `κ`. -/
def resPar (κ : IfacePair C → ℤ) (m : NPar B) : NPar C :=
  (fun z => ((hR.pEnd (.inl z)).cst m, (hR.pEnd (.inr (.inl z))).cst m, (hR.pEnd (.inl z)).phase m,
      ((hR.pEnd (.inr (.inl z))).phase m - (hR.pEnd (.inl z)).phase m + κ z) / covOf C z.1.1),
    fun z => ((hR.pEnd (.inr (.inr z))).cst m, (hR.pEnd (.inr (.inr z))).phase m))

theorem cst_resPar (κ : IfacePair C → ℤ) (m : NPar B) : ∀ a : PEnd C, a.cst (hR.resPar κ m) = (hR.pEnd a).cst m
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem phase_resPar (κ : IfacePair C → ℤ) (m : NPar B) : ∀ a : PEnd C, ((a.phase (hR.resPar κ m) : ℝ) : S¹) = (hR.pEnd a).phase m
  | .inl _ => rfl
  | .inr (.inl z) => circle_eq_iff.2 ⟨κ z, by simp only [PEnd.phase, resPar]; rw [mul_div_cancel₀ _ (covOf_ne_zero _)]; ring⟩
  | .inr (.inr _) => rfl

/-- At an interface pair of `B` the parameter `ϑ` is that of `B`, if `κ = 0`. -/
theorem angle_resPar {k' : ℕ} {δ₂ : OrbitsStar H → ℝ} (hB : B.IsBuilding k' δ₂) (κ : IfacePair C → ℤ) (m : NPar B) (z : IfacePair C) (hz : B.IsIface (e z.1.1) (e z.1.2)) (hκ : κ z = 0) :
    ((hR.resPar κ m).1 z).2.2.2 = (m.1 ⟨(e z.1.1, e z.1.2), hz⟩).2.2.2 := by
  have h1 : hR.pEnd (.inl z) = .inl ⟨(e z.1.1, e z.1.2), hz⟩ := PEnd.pt_injective hB (hR.pt_pEnd _)
  have h2 : hR.pEnd (.inr (.inl z)) = .inr (.inl ⟨(e z.1.1, e z.1.2), hz⟩) := PEnd.pt_injective hB (hR.pt_pEnd _)
  have h3 : covOf C z.1.1 = covOf B (e z.1.1) := (perOf_congr (hR.orbit _)).2
  simp only [resPar, h1, h2, PEnd.phase, hκ, h3]
  rw [Int.cast_zero, add_zero, add_sub_cancel_left, mul_div_cancel_left₀ _ (covOf_ne_zero _)]

theorem contDiff_resPar [Fintype (FreePunct B)] [Fintype (FreePunct C)] (κ : IfacePair C → ℤ) : ContDiff ℝ ∞ (hR.resPar κ) :=
  (contDiff_pi.2 fun _ => (PEnd.contDiff_cst _).prodMk ((PEnd.contDiff_cst _).prodMk ((PEnd.contDiff_phase _).prodMk
    ((((PEnd.contDiff_phase _).sub (PEnd.contDiff_phase _)).add contDiff_const).div_const _)))).prodMk
  (contDiff_pi.2 fun _ => (PEnd.contDiff_cst _).prodMk (PEnd.contDiff_phase _))

/-! ## 5. The standard maps -/

variable {𝔅' : BuildingDisks C} {𝔅 : BuildingDisks B} {L' : BaseLoops C N} {L : BaseLoops B N}

include hR in
/-- A disc of `B` at a puncture which contains a point `e y` is a disc of `C`. -/
theorem exists_disc (hD : DiscRestr 𝔅' 𝔅 e) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct) {y : (NodedSurface.sigma Y').S} (hy : e y ∈ (𝔅.chart z).symm '' closedBall 0 1) :
    ∃ y₀ ∈ C.punct, e y₀ = z ∧ y ∈ (𝔅'.chart y₀).symm '' closedBall 0 1 := by
  have h1 : IsPreconnected ((𝔅.chart z).symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart z).continuousOn_symm.mono (𝔅.isHolChart (Or.inl hz)).2)
  obtain ⟨y₀, rfl⟩ := h1.subset_isClopen hR.emb.isClopen_range ⟨_, hy, y, rfl⟩ (𝔅.mem_disc (Or.inl hz))
  have h2 := (hR.punct y₀).1 hz
  obtain ⟨w, hw, h3⟩ := hy
  exact ⟨y₀, h2, rfl, w, hw, hR.emb.injective ((hD y₀ (Or.inl h2) w hw).trans h3)⟩

/-- **The standard map of `C` is that of `B` composed with `e`**, off the punctures. -/
theorem stdMap_resPar {k k' : ℕ} {δ₁ δ₂ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (hB : B.IsBuilding k' δ₂) (hD : DiscRestr 𝔅' 𝔅 e) (hL : LoopRestr L' L e) (κ : IfacePair C → ℤ) (m : NPar B)
    {y : (NodedSurface.sigma Y').S} (hy : y ∉ C.punct) : stdMap 𝔅' L' (hR.resPar κ m) y = stdMap 𝔅 L m (e y) := by
  by_cases h : ∃ z ∈ C.punct, y ∈ (𝔅'.chart z).symm '' closedBall 0 1
  · obtain ⟨z, hz, h1⟩ := h
    obtain ⟨a, rfl⟩ := PEnd.exists_pt hz
    obtain ⟨w, hw, rfl⟩ := h1
    have e1 := hD a.pt (Or.inl hz) w hw
    have hae := hR.pt_pEnd a
    have hz' : e a.pt ∈ B.punct := (hR.punct _).2 hz
    have ht := (𝔅'.isHolChart (Or.inl hz)).2 hw
    have ht' := (𝔅.isHolChart (Or.inl hz')).2 hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      have h2 := (𝔅'.isHolChart (Or.inl hz)).1
      refine hy ?_
      rw [← h2.2.1, (𝔅'.chart a.pt).left_inv h2.1]; exact hz
    have hTk := perOf_congr (hR.orbit a.pt)
    rw [stdMap_of_mem hC _ (e := a) ⟨w, hw, rfl⟩, e1, stdMap_of_mem hB m (e := hR.pEnd a) (by rw [hae]; exact ⟨w, hw, rfl⟩), endPart, endPart, hae,
      endTerm_eq ((𝔅'.chart a.pt).map_target ht) (by rw [(𝔅'.chart a.pt).right_inv ht]; exact hw0),
      endTerm_eq ((𝔅.chart (e a.pt)).map_target ht') (by rw [(𝔅.chart (e a.pt)).right_inv ht']; exact hw0),
      (𝔅'.chart a.pt).right_inv ht, (𝔅.chart (e a.pt)).right_inv ht', hR.sgn_pEnd hC hB, hR.cst_resPar, hTk.1, hTk.2, hL.emb, hL.γ]
    simp only [stdVal, AddCircle.coe_add (1 : ℝ), hR.phase_resPar]
  · rw [stdMap_of_notMem _ fun z hz h1 => h ⟨z, hz, h1⟩, stdMap_of_notMem _ fun z hz h1 => ?_]
    obtain ⟨y₀, h2, -, h3⟩ := hR.exists_disc hD hz h1
    exact h ⟨y₀, h2, h3⟩

/-! ## 6. The restriction -/

variable {δ : WeightSequence J} (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- Composition with `e` on the spaces `H_σ`. -/
def compE (N : ℕ) : ScOperator ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) ((endSystem δ hC).sp (ℝ × RN N) 3 (by norm_num)) :=
  ((hR.embCompat hC hB).exists_compOp (ℝ × RN N) (ℓ := 3) (by norm_num)).choose

theorem ev_compE (m : ℕ) (v : ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) m) (y : (NodedSurface.sigma Y').S) :
    (endSystem δ hC).ev (ℝ × RN N) (by norm_num) m y (hR.compE hC hB N m v) = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) m (e y) v :=
  ((hR.embCompat hC hB).exists_compOp (ℝ × RN N) (ℓ := 3) (by norm_num)).choose_spec m v y

/-- **The restriction of the maps** `ũ ↦ ũ ∘ e`. -/
def resZ (κ : IfacePair C → ℤ) (v : (ZSp δ hB N) 0) : (ZSp δ hC N) 0 := ZSp.mk (hR.resPar κ (ZSp.par v)) (hR.compE hC hB N 0 (ZSp.rest v))

/-- **It is sc-smooth.** -/
theorem isScSmooth_resZ (κ : IfacePair C → ℤ) : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hC N) univ (hR.resZ hC hB κ) := by
  let _ := hB.fintypeFree
  let _ := hC.fintypeFree
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ ZSp.par :=
    (ScBanach.prodFstOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) univ ZSp.rest :=
    (ScBanach.prodSndOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu
  have h3 : IsScSmooth (E := ScBanach.const (NPar B)) (F := ScBanach.const (NPar C)) univ (hR.resPar κ) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) (hR.contDiff_resPar κ).contDiffOn
  exact IsScSmooth.scPair hu (IsScSmooth.comp hu (isScDomain_univ _) h3 h1 (mapsTo_univ _ _))
    (IsScSmooth.comp hu (isScDomain_univ _) ((hR.compE hC hB N).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _))

/-- **The map of the restriction is the map composed with `e`.** -/
theorem mapOf_resZ (hD : DiscRestr 𝔅' 𝔅 e) (hL : LoopRestr L' L e) (κ : IfacePair C → ℤ) (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y').S} (hy : y ∉ C.punct) :
    mapOf δ 𝔅' L' hC (hR.resZ hC hB κ v) y = mapOf δ 𝔅 L hB v (e y) := by
  rw [mapOf_eq, mapOf_eq, resZ, ZSp.par_mk, ZSp.rest_mk, hR.ev_compE, hR.stdMap_resPar hC hB hD hL κ _ hy]

include hR in
/-- The differentials of the coordinates. -/
theorem dφ_chart (hD : DiscRestr 𝔅' 𝔅 e) (hC : C.IsBuilding 3 (δ.δ 0).δ) {y : (NodedSurface.sigma Y').S} (hy : y ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts) (v : E2) :
    (NodedSurface.sigma Y').dφ (𝔅'.chart y) y v = (NodedSurface.sigma Y).dφ (𝔅.chart (e y)) (e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := by
  obtain ⟨h1, h1t⟩ := 𝔅'.isHolChart hy
  obtain ⟨h2, h2t⟩ := 𝔅.isHolChart (hR.mem_ends hC hy)
  have h3 : ∀ᶠ z in 𝓝 y, 𝔅'.chart y z = 𝔅.chart (e y) (e z) := by
    have h4 : ∀ᶠ z in 𝓝 y, 𝔅'.chart y z ∈ ball (0 : ℂ) 1 := ((𝔅'.chart y).continuousAt h1.1).eventually (isOpen_ball.mem_nhds (by rw [h1.2.1]; simp))
    filter_upwards [h4, (𝔅'.chart y).open_source.mem_nhds h1.1] with z hz hzs
    have h5 := hD y hy _ (ball_subset_closedBall hz)
    rw [(𝔅'.chart y).left_inv hzs] at h5
    rw [h5, (𝔅.chart (e y)).right_inv (h2t (ball_subset_closedBall hz))]
  have h6 := mfderiv_comp y (h2.2.2 _ h2.1).1 (hR.emb.mdiff y)
  have h7 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝔅'.chart y) y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝔅.chart (e y) ∘ e) y := Filter.EventuallyEq.mfderiv_eq h3
  exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) (h7.trans h6)

/-- **The angles at the interface pairs of `B`.** -/
theorem angleOf_resZ (hD : DiscRestr 𝔅' 𝔅 e) (κ : IfacePair C → ℤ) (v : (ZSp δ hB N) 0) (z : IfacePair C) (hz : B.IsIface (e z.1.1) (e z.1.2)) (hκ : κ z = 0) :
    angleOf δ 𝔅' hC (hR.resZ hC hB κ v) z.1.1 z.1.2 = Prod.map (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z.1.1) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z.1.2) ⁻¹' angleOf δ 𝔅 hB v (e z.1.1) (e z.1.2) := by
  ext w
  have h1 := hR.angle_resPar hB κ (ZSp.par v) z hz hκ
  have h2 := hR.dφ_chart hD hC (Or.inr z.2.mem_nodalPts.1) w.1
  have h3 := hR.dφ_chart hD hC (Or.inr z.2.mem_nodalPts.2) w.2
  refine (mem_angleOf _).trans (Iff.trans ?_ (mem_angleOf _).symm)
  rw [resZ, ZSp.par_mk, h2, h3]
  constructor
  · rintro ⟨_, r, hr, h4⟩; exact ⟨hz, r, hr, h1 ▸ h4⟩
  · rintro ⟨_, r, hr, h4⟩; exact ⟨z.2, r, hr, h1.symm ▸ h4⟩

/-- **The centre is mapped to the centre**, for suitable integers `κ`, which are `0` at the interface pairs of `B`. -/
theorem exists_isCenter_resZ [T2Space Q] (hD : DiscRestr 𝔅' 𝔅 e) (hL : LoopRestr L' L e) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝔅 L v₀) :
    ∃ κ : IfacePair C → ℤ, (∀ z, B.IsIface (e z.1.1) (e z.1.2) → κ z = 0) ∧ IsCenter 𝔅' L' (hR.resZ hC hB κ v₀) := by
  classical
  obtain ⟨v', h1, h2⟩ := exists_center 𝔅' L' hC
  have hmap : ∀ κ, ∀ x ∉ C.punct, mapOf δ 𝔅' L' hC (hR.resZ hC hB κ v₀) x = (C.a x, L'.emb (C.u x)) := fun κ x hx => by
    rw [hR.mapOf_resZ hC hB hD hL κ v₀ hx, h₀.1 _ fun h => hx ((hR.punct x).1 h), hR.a, hR.u, hL.emb]
  have h3 := ((mapOf_eq_iff hC).1 fun x hx => (h1 x hx).trans (hmap 0 x hx).symm).2
  choose n₁ hn₁ using fun z : IfacePair C => circle_eq_iff.1 ((h3 (.inl z)).2.trans (hR.phase_resPar 0 _ _))
  choose n₂ hn₂ using fun z : IfacePair C => circle_eq_iff.1 ((h3 (.inr (.inl z))).2.trans (hR.phase_resPar 0 _ _))
  refine ⟨fun z => if B.IsIface (e z.1.1) (e z.1.2) then 0 else n₂ z - n₁ z, fun z hz => if_pos hz, hmap _, fun z z' => ?_⟩
  by_cases hz : C.IsIface z z'
  · by_cases hz' : B.IsIface (e z) (e z')
    · rw [hR.angleOf_resZ hC hB hD _ v₀ ⟨(z, z'), hz⟩ hz' (if_pos hz'), h₀.2, hR.angle z z' hz hz']
    · rw [← h2 z z']
      refine (angleOf_eq_iff hC (𝔅 := 𝔅') ⟨(z, z'), hz⟩).2 (congrArg _ ?_)
      have h4 : ((ZSp.par v').1 ⟨(z, z'), hz⟩).2.2.1 = _ := hn₁ ⟨(z, z'), hz⟩
      have h5 : ((ZSp.par v').1 ⟨(z, z'), hz⟩).2.2.1 + covOf C z * ((ZSp.par v').1 ⟨(z, z'), hz⟩).2.2.2 = _ := hn₂ ⟨(z, z'), hz⟩
      rw [resZ, ZSp.par_mk]
      simp only [resPar, if_neg hz']
      rw [div_eq_iff (covOf_ne_zero _)]
      push_cast
      linarith
  · rw [← h2 z z']
    ext w
    exact ⟨fun h => absurd ((mem_angleOf _).1 h).1 hz, fun h => absurd ((mem_angleOf _).1 h).1 hz⟩

end BuildingData.IsRestr

end Data

end SFT
