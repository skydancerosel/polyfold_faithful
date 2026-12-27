import SFT.Orientation.NeckSurfGlue
import SFT.Building.GluedFibre

/-!
# The glued surfaces of the building and their necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.1.

`Y` is a family of noded surfaces with small discs `𝒟`, and `a` are gluing parameters. The nodal pairs with a parameter `≠ 0` are the pairs `(x_i, y_i)`, and the coordinates of the frames at these points are the coordinates of the discs up to rotations `r`, such that the gluing rule is
`z_{x_i} z_{y_i} = e^{-2π · 2 R_i}`. Then the projection to the glued surface satisfies the conditions `NeckGlue`.

* `GlueEnds`: the points with weights of the glued surface are the images of those of the surface; **`exists_glueEnds`**.
* `DiskFrames`: the frames at the glued pairs.
* **`DiskFrames.neckGlue`**: the glued surface satisfies `NeckGlue`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- The surface with the complex structure `k`. -/
abbrev srcK (k : ∀ c, AlmostComplexStructure E2 (Y c).S) : NodedSurface := (NodedSurface.sigma Y).withJ (MultiDisks.withK k).j

/-! ## 1. The points with weights -/

/-- **The points with weights of the glued surface** are the images of the points of the surface with weights which are not glued. -/
structure GlueEnds (W : EndSystem (srcK k)) (W' : EndSystem (𝒟.glued a hk)) : Prop where
  pts : ∀ y ∈ 𝒟.dom a, 𝒟.proj a hk y ∈ W'.pts ↔ y ∈ W.pts
  w : ∀ m, ∀ y ∈ 𝒟.dom a, y ∈ W.pts → W'.w m (𝒟.proj a hk y) = W.w m y
  Γ : ∀ y ∈ 𝒟.dom a, 𝒟.proj a hk y ∈ W'.Γ ↔ y ∈ W.Γ
  D : ∀ y ∈ 𝒟.dom a, ∀ z ∈ 𝒟.dom a, s(𝒟.proj a hk y, 𝒟.proj a hk z) ∈ W'.D ↔ s(y, z) ∈ W.D

section Ends

variable {W : EndSystem (srcK k)} (only : ∀ y ∈ W.pts, ∀ x : nodalPts (Y y.1), (a y.1).at' x ≠ 0 → y.2 ∈ (𝒟 y.1).cdisk x 1 → y.2 = x.1)

include only in
/-- A point with a weight which is not glued lies outside the discs of the glued pairs. -/
lemma core_of_pts {y : (NodedSurface.sigma Y).S} (hy : y ∈ W.pts) (hd : y ∈ 𝒟.dom a) : y ∈ 𝒟.core a := fun x h0 hx => by
  have e := only y hy x h0 hx
  exact hd x h0 (e ▸ SmallDiskStructure.self_mem_cdisk x (norm_nonneg _))

/-- The two points of a nodal pair are both glued or both not glued. -/
lemma dom_of_node {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (hz : z ∈ 𝒟.dom a) : a.at' z = 0 ∧ z' ∈ 𝒟.dom a := by
  have h1 : z ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, h, Sym2.mem_mk_left _ _⟩
  have h2 : z' ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, h, Sym2.mem_mk_right _ _⟩
  have h3 := (MultiDisks.nodal_mem_dom_iff h1).1 hz
  exact ⟨h3, (MultiDisks.nodal_mem_dom_iff h2).2 ((a.at_eq_of_mem_nodes h).symm.trans h3)⟩

include only in
/-- **The points with weights of the glued surface exist.** -/
theorem exists_glueEnds : ∃ W' : EndSystem (𝒟.glued a hk), GlueEnds hk W W' := by
  classical
  let π := 𝒟.proj a hk
  let rep : (𝒟.glued a hk).S → (NodedSurface.sigma Y).S := fun ζ => if h : ∃ y, (y ∈ W.pts ∧ y ∈ 𝒟.dom a) ∧ π y = ζ then h.choose else (MultiDisks.exists_rep hk ζ).choose
  have key : ∀ y ∈ W.pts, y ∈ 𝒟.dom a → ∀ z ∈ 𝒟.dom a, π y = π z → y = z := fun y h1 h2 z h3 e => MultiDisks.eq_of_proj_eq hk (core_of_pts only h1 h2) h3 e
  have hrep : ∀ y ∈ W.pts, y ∈ 𝒟.dom a → rep (π y) = y := fun y h1 h2 => by
    have h : ∃ y', (y' ∈ W.pts ∧ y' ∈ 𝒟.dom a) ∧ π y' = π y := ⟨y, ⟨h1, h2⟩, rfl⟩
    refine (dif_pos h : rep (π y) = h.choose).trans ?_
    exact key _ h.choose_spec.1.1 h.choose_spec.1.2 _ h2 h.choose_spec.2
  let W' : EndSystem (𝒟.glued a hk) :=
    { Γ := π '' (W.Γ ∩ 𝒟.dom a)
      D := {e | ∃ z z', s(z, z') ∈ W.D ∧ z ∈ 𝒟.dom a ∧ e = s(π z, π z')}
      finite := (W.finite.subset inter_subset_left).image _
      sub := by
        rintro _ ⟨z, z', h1, h2, rfl⟩
        exact (MultiDisks.mem_nodes_glued hk).2 ⟨z, z', W.sub h1, (dom_of_node (W.sub h1) h2).1, rfl, rfl⟩
      disj := by
        rintro _ ⟨z, z', h1, h2, rfl⟩ ζ hζ ⟨y, ⟨hy, hyd⟩, e⟩
        rcases Sym2.mem_iff.1 hζ with rfl | rfl
        · exact W.disj _ h1 y (key y (Or.inl hy) hyd z h2 e ▸ Sym2.mem_mk_left _ _) hy
        · exact W.disj _ h1 y (key y (Or.inl hy) hyd z' (dom_of_node (W.sub h1) h2).2 e ▸ Sym2.mem_mk_right _ _) hy
      w := fun m ζ => W.w m (rep ζ)
      pos := fun _ => W.pos _
      mono := fun _ => W.mono _
      lt := fun _ _ => W.lt _ _ }
  have g1 : ∀ y ∈ 𝒟.dom a, π y ∈ W'.Γ ↔ y ∈ W.Γ := fun y hy => ⟨fun ⟨z, ⟨h1, h2⟩, e⟩ => key z (Or.inl h1) h2 y hy e ▸ h1, fun h => ⟨y, ⟨h, hy⟩, rfl⟩⟩
  refine ⟨W', ⟨fun y hy => ⟨?_, ?_⟩, fun m y hy h => congrArg (W.w m) (hrep y h hy), g1, fun y hy z hz => ⟨?_, fun h => ⟨y, z, h, hy, rfl⟩⟩⟩⟩
  · rintro (h | ⟨_, ⟨z, z', h1, h2, rfl⟩, h⟩)
    · exact Or.inl ((g1 y hy).1 h)
    · rcases Sym2.mem_iff.1 h with e | e
      · exact Or.inr ⟨_, h1, key z (Or.inr ⟨_, h1, Sym2.mem_mk_left _ _⟩) h2 y hy e.symm ▸ Sym2.mem_mk_left _ _⟩
      · exact Or.inr ⟨_, h1, key z' (Or.inr ⟨_, h1, Sym2.mem_mk_right _ _⟩) (dom_of_node (W.sub h1) h2).2 y hy e.symm ▸ Sym2.mem_mk_right _ _⟩
  · rintro (h | ⟨e, h1, h2⟩)
    · exact Or.inl ((g1 y hy).2 h)
    · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 h2
      exact Or.inr ⟨_, ⟨y, z, h1, hy, rfl⟩, Sym2.mem_mk_left _ _⟩
  · rintro ⟨u, v, h1, h2, e⟩
    have pu : u ∈ W.pts := Or.inr ⟨_, h1, Sym2.mem_mk_left _ _⟩
    have pv : v ∈ W.pts := Or.inr ⟨_, h1, Sym2.mem_mk_right _ _⟩
    have hv := (dom_of_node (W.sub h1) h2).2
    have h1' : s(v, u) ∈ W.D := by rw [Sym2.eq_swap]; exact h1
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← key u pu h2 y hy e1.symm, ← key v pv hv z hz e2.symm]; exact h1
    · rw [← key v pv hv y hy e1.symm, ← key u pu h2 z hz e2.symm]; exact h1'

end Ends

/-! ## 2. The frames at the glued pairs -/

variable {W : EndSystem (srcK k)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : (srcK k).S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]

/-- The two points of the pair `i`. -/
def pairNode {c : 𝒩 → I} (x : ∀ i, nodalPts (Y (c i))) (b : Bool) (i : 𝒩) : nodalPts (Y (c i)) := bif b then x i else partner (x i)

variable (𝒟 a) in
/-- **The frames at the glued pairs.** The coordinate of the frame is the one of the disc up to a rotation `r`, and the gluing rule in these coordinates is `z z' = e^{-2π · 2 R_i}`. -/
structure DiskFrames (Φ : Bool → ∀ i, B.Frame (V i) A) (R : 𝒩 → ℝ) (c : 𝒩 → I) (x : ∀ i, nodalPts (Y (c i))) (r : Bool → 𝒩 → ℂ) : Prop where
  chart : ∀ b i, ∀ p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1, (⟨c i, p⟩ : (NodedSurface.sigma Y).S) ∈ (Φ b i).φ.source ∧ (Φ b i).φ ⟨c i, p⟩ = r b i * (𝒟 (c i)).chart (pairNode x b i) p
  norm : ∀ b i, ‖r b i‖ = 1
  par : ∀ i, (a (c i)).at' (x i) * (r true i * r false i) = expPolar (2 * R i, 0)
  all : ∀ c' (y : nodalPts (Y c')), (a c').at' y ≠ 0 → ∃ b i, (⟨c', y⟩ : Σ c, nodalPts (Y c)) = ⟨c i, pairNode x b i⟩
  inj : ∀ b i b' i', (⟨c i, pairNode x b i⟩ : Σ c, nodalPts (Y c)) = ⟨c i', pairNode x b' i'⟩ → (b, i) = (b', i')
  le : ∀ i, 7 ≤ R i

namespace DiskFrames

variable {Φ : Bool → ∀ i, B.Frame (V i) A} {R : 𝒩 → ℝ} {c : 𝒩 → I} {x : ∀ i, nodalPts (Y (c i))} {r : Bool → 𝒩 → ℂ} (T : DiskFrames 𝒟 a Φ R c x r)

lemma partner_node (b : Bool) (i : 𝒩) : partner (pairNode x b i) = pairNode x (!b) i := by
  cases b
  exacts [partner_partner _, rfl]

/-- Two discs with a common point are equal. -/
lemma node_eq {c c' : I} {y : nodalPts (Y c)} {y' : nodalPts (Y c')} {p : (Y c).S} {p' : (Y c').S} (h : p ∈ (𝒟 c).cdisk y 1) (h' : p' ∈ (𝒟 c').cdisk y' 1) (e : (⟨c, p⟩ : (NodedSurface.sigma Y).S) = ⟨c', p'⟩) : (⟨c, y⟩ : Σ c, nodalPts (Y c)) = ⟨c', y'⟩ := by
  obtain rfl : c = c' := congrArg Sigma.fst e
  obtain rfl := sigma_mk_injective e
  obtain rfl := SmallDiskStructure.eq_of_mem h h'
  rfl

include T

lemma r_ne (b : Bool) (i : 𝒩) : r b i ≠ 0 := norm_ne_zero_iff.1 (by rw [T.norm]; exact one_ne_zero)

lemma norm_at (b : Bool) (i : 𝒩) : ‖(a (c i)).at' (pairNode x b i)‖ = Real.exp (-2 * Real.pi * (2 * R i)) := by
  have e : ‖(a (c i)).at' (x i)‖ = Real.exp (-2 * Real.pi * (2 * R i)) := by
    have := congrArg (fun z : ℂ => ‖z‖) (T.par i)
    beta_reduce at this
    rwa [norm_mul, norm_mul, T.norm, T.norm, mul_one, mul_one, GWMemoir.norm_expPolar] at this
  cases b
  · change ‖(a (c i)).at' (partner (x i))‖ = _
    rw [PlumbingPar.at_partner]; exact e
  · exact e

lemma at_ne (b : Bool) (i : 𝒩) : (a (c i)).at' (pairNode x b i) ≠ 0 := norm_ne_zero_iff.1 (by rw [T.norm_at]; exact (Real.exp_pos _).ne')

/-- The product of the coordinates of points of the two discs which are identified. -/
lemma at_mul (b : Bool) (i : 𝒩) : (a (c i)).at' (pairNode x b i) * (r b i * r (!b) i) = expPolar (2 * R i, 0) := by
  cases b
  · change (a (c i)).at' (partner (x i)) * (r false i * r true i) = _
    rw [PlumbingPar.at_partner, mul_comm (r false i)]; exact T.par i
  · exact T.par i

/-- The points near the puncture are the points of the disc. -/
lemma exists_disc {b : Bool} {i : 𝒩} {y : (srcK k).S} (hy : y ∈ (Φ b i).φ.source) (hn : ‖(Φ b i).φ y‖ ≤ 1) : ∃ p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1, y = (⟨c i, p⟩ : (NodedSurface.sigma Y).S) ∧ ‖(𝒟 (c i)).chart (pairNode x b i) p‖ = ‖(Φ b i).φ y‖ := by
  have h1 : ‖(r b i)⁻¹ * (Φ b i).φ y‖ = ‖(Φ b i).φ y‖ := by rw [norm_mul, norm_inv, T.norm, inv_one, one_mul]
  have h2 : (𝒟 (c i)).pt (pairNode x b i) ((r b i)⁻¹ * (Φ b i).φ y) ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1 := ⟨SmallDiskStructure.pt_mem_source (h1.trans_le hn), by rw [SmallDiskStructure.chart_pt (h1.trans_le hn)]; exact h1.trans_le hn⟩
  obtain ⟨h3, h4⟩ := T.chart b i _ h2
  refine ⟨_, h2, (Φ b i).φ.injOn hy h3 ?_, by rw [SmallDiskStructure.chart_pt (h1.trans_le hn)]; exact h1⟩
  rw [h4, SmallDiskStructure.chart_pt (h1.trans_le hn), mul_inv_cancel_left₀ (T.r_ne b i)]

lemma chart_norm {b : Bool} {i : 𝒩} {p : (Y (c i)).S} (hp : p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1) : ‖(Φ b i).φ (⟨c i, p⟩ : (NodedSurface.sigma Y).S)‖ = ‖(𝒟 (c i)).chart (pairNode x b i) p‖ := by
  rw [(T.chart b i p hp).2, norm_mul, T.norm, one_mul]

lemma mem_target (b : Bool) (i : 𝒩) {w : ℂ} (hw : ‖w‖ ≤ 1) : w ∈ (Φ b i).φ.target := by
  have h1 : ‖(r b i)⁻¹ * w‖ ≤ 1 := by rw [norm_mul, norm_inv, T.norm, inv_one, one_mul]; exact hw
  obtain ⟨h3, h4⟩ := T.chart b i ((𝒟 (c i)).pt (pairNode x b i) ((r b i)⁻¹ * w)) ⟨SmallDiskStructure.pt_mem_source h1, by rw [SmallDiskStructure.chart_pt h1]; exact h1⟩
  rw [SmallDiskStructure.chart_pt h1, mul_inv_cancel_left₀ (T.r_ne b i)] at h4
  exact h4 ▸ (Φ b i).φ.map_source h3

lemma exp_le_one {s : ℝ} (hs : 0 ≤ s) : Real.exp (-2 * Real.pi * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

/-- The point `(s, t)` of a frame, `s ≥ 0`, is a point of the disc. -/
lemma nk_disc (b : Bool) (i : 𝒩) (q : ℝ × ℝ) (hq : 0 ≤ (pos b (R i) q).1) : ∃ p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1, nkPt Φ R b i q = (⟨c i, p⟩ : (NodedSurface.sigma Y).S) ∧ r b i * (𝒟 (c i)).chart (pairNode x b i) p = expPolar (pos b (R i) q) := by
  have h0 : ‖expPolar (pos b (R i) q)‖ ≤ 1 := by rw [GWMemoir.norm_expPolar]; exact T.exp_le_one hq
  have h1 := T.mem_target b i h0
  have h2 : (Φ b i).φ (nkPt Φ R b i q) = expPolar (pos b (R i) q) := (Φ b i).φ.right_inv h1
  obtain ⟨p, hp, e, -⟩ := T.exists_disc ((Φ b i).φ.map_target h1) (h2.symm ▸ h0)
  exact ⟨p, hp, e, by rw [← (T.chart b i p hp).2, ← h2]; exact congrArg _ e.symm⟩

/-- Points of the closed cap are points of the disc. -/
lemma of_ccap {b : Bool} {i : 𝒩} {s : ℝ} (hs : 0 ≤ s) {y : (srcK k).S} (hy : y ∈ ccap (Φ b i) s) : ∃ p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1, y = (⟨c i, p⟩ : (NodedSurface.sigma Y).S) :=
  let ⟨p, h1, h2, _⟩ := T.exists_disc hy.1 (hy.2.trans (T.exp_le_one hs)); ⟨p, h1, h2⟩

lemma cap_node {b b' : Bool} {i i' : 𝒩} {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') {y : (srcK k).S} (h : y ∈ ccap (Φ b i) s) (h' : y ∈ ccap (Φ b' i') s') : (b, i) = (b', i') := by
  obtain ⟨p, h1, rfl⟩ := T.of_ccap hs h
  obtain ⟨p', h2, e⟩ := T.of_ccap hs' h'
  exact T.inj _ _ _ _ (node_eq h1 h2 e)

/-- **The gluing rule** in the coordinates of the frames. -/
theorem glue_pt (i : 𝒩) {q : ℝ × ℝ} (hq : |q.1| < R i) (b : Bool) : 𝒟.Rel a (nkPt (X := srcK k) Φ R b i q) (nkPt (X := srcK k) Φ R (!b) i q) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have hpos : ∀ b, 0 < (pos b (R i) q).1 := fun b => by
    cases b
    · change 0 < R i - q.1; linarith
    · change 0 < q.1 + R i; linarith
  have hlt : ∀ b, ‖expPolar (pos b (R i) q)‖ < 1 := fun b => by rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, hpos b, mul_pos Real.pi_pos (hpos b)]
  obtain ⟨p, a1, a2, a3⟩ := T.nk_disc b i q (hpos b).le
  obtain ⟨p', b1, b2, b3⟩ := T.nk_disc (!b) i q (hpos _).le
  have a4 : ‖(𝒟 (c i)).chart (pairNode x b i) p‖ < 1 := by have := hlt b; rwa [← a3, norm_mul, T.norm, one_mul] at this
  have b4 : ‖(𝒟 (c i)).chart (pairNode x (!b) i) p'‖ < 1 := by have := hlt (!b); rwa [← b3, norm_mul, T.norm, one_mul] at this
  refine ⟨c i, pairNode x b i, p, p', a2, b2, T.at_ne b i, ⟨a1.1, a4⟩, ?_, ?_⟩
  · rw [partner_node]; exact ⟨b1.1, b4⟩
  · rw [partner_node]
    refine mul_right_cancel₀ (mul_ne_zero (T.r_ne b i) (T.r_ne (!b) i)) ?_
    rw [T.at_mul b i, mul_mul_mul_comm, mul_comm _ (r b i), mul_comm _ (r (!b) i), a3, b3, ← GWMemoir.General.expPolar_add]
    refine congrArg expPolar ?_
    cases b
    · change (R i - q.1 + (q.1 + R i), -q.2 + q.2) = _; exact Prod.ext (by ring) (by ring)
    · change (q.1 + R i + (R i - q.1), q.2 + -q.2) = _; exact Prod.ext (by ring) (by ring)

/-- Points which are identified are points of the discs of one pair, and one of them has `s ≥ R_i`. -/
theorem rel_cases {y z : (NodedSurface.sigma Y).S} (h : 𝒟.Rel a y z) : ∃ b i p p', p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1 ∧ p' ∈ (𝒟 (c i)).cdisk (pairNode x (!b) i) 1 ∧ y = ⟨c i, p⟩ ∧ z = ⟨c i, p'⟩ ∧
    (𝒟 (c i)).chart (pairNode x b i) p * (𝒟 (c i)).chart (pairNode x (!b) i) p' = (a (c i)).at' (pairNode x b i) := by
  obtain ⟨c', n, p, p', rfl, rfl, h0, h1, h2, h3⟩ := h
  obtain ⟨b, i, e⟩ := T.all c' n h0
  obtain rfl : c' = c i := congrArg Sigma.fst e
  obtain rfl := eq_of_heq (Sigma.mk.inj e).2
  rw [partner_node] at h2 h3
  exact ⟨b, i, p, p', SmallDiskStructure.disk_subset_cdisk _ _ h1, SmallDiskStructure.disk_subset_cdisk _ _ h2, rfl, rfl, h3⟩

lemma mem_ccap_iff {b : Bool} {i : 𝒩} {p : (Y (c i)).S} (hp : p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1) {s : ℝ} : (⟨c i, p⟩ : (NodedSurface.sigma Y).S) ∈ ccap (Φ b i) s ↔ ‖(𝒟 (c i)).chart (pairNode x b i) p‖ ≤ Real.exp (-2 * Real.pi * s) :=
  ⟨fun h => T.chart_norm hp ▸ h.2, fun h => ⟨(T.chart b i p hp).1, (T.chart_norm hp).trans_le h⟩⟩

lemma outer_subset : outer Φ R ⊆ 𝒟.dom a := fun y hy n h0 hn => by
  obtain ⟨c', p⟩ := y
  obtain ⟨b, i, e⟩ := T.all c' n h0
  obtain rfl : c' = c i := congrArg Sigma.fst e
  obtain rfl := eq_of_heq (Sigma.mk.inj e).2
  have h7 := T.le i
  have h1 := hn.2.trans_eq (T.norm_at b i)
  refine hy b i ((T.mem_ccap_iff ⟨hn.1, h1.trans (T.exp_le_one (by linarith))⟩).2 (h1.trans (Real.exp_le_exp.2 ?_)))
  nlinarith [Real.pi_pos]

lemma ccap_ne {b : Bool} {i : 𝒩} {y : (srcK k).S} (hy : y ∈ ccap (Φ b i) (R i - 1)) (hd : y ∈ 𝒟.dom a) : ∃ q : ℝ × ℝ, y = nkPt Φ R b i q ∧ R i - 1 ≤ (pos b (R i) q).1 ∧ (pos b (R i) q).1 < 2 * R i := by
  have h7 := T.le i
  obtain ⟨p, hp, rfl⟩ := T.of_ccap (by linarith) hy
  have h1 : Real.exp (-2 * Real.pi * (2 * R i)) < ‖(𝒟 (c i)).chart (pairNode x b i) p‖ := by
    rw [← T.norm_at b i]
    exact not_le.1 fun h => hd (pairNode x b i) (T.at_ne b i) ⟨hp.1, h⟩
  rcases cases_polar hy.1 with e | ⟨p', hp', e⟩
  · have h2 := T.chart_norm hp
    rw [e, (Φ b i).hφ.2.1, norm_zero] at h2
    rw [← h2] at h1; exact absurd h1 (not_lt.2 (Real.exp_pos _).le)
  · obtain ⟨q, rfl⟩ := pos_surj b (R i) p'
    refine ⟨q, e.symm, (polar_mem_ccap hp').1 (e ▸ hy), ?_⟩
    have h2 : ‖(Φ b i).φ (X := srcK k) (⟨c i, p⟩ : (NodedSurface.sigma Y).S)‖ = Real.exp (-2 * Real.pi * (pos b (R i) q).1) := by
      rw [← e, NodedSurface.polar, (Φ b i).φ.right_inv hp', GWMemoir.norm_expPolar]
    rw [← T.chart_norm hp, h2, Real.exp_lt_exp] at h1
    nlinarith [Real.pi_pos]

lemma nk_outer {b : Bool} {i : 𝒩} {q : ℝ × ℝ} (h1 : 0 ≤ (pos b (R i) q).1) (h2 : (pos b (R i) q).1 < R i - 1) : nkPt Φ R b i q ∈ outer Φ R := fun b' i' h => by
  have ht : expPolar (pos b (R i) q) ∈ (Φ b i).φ.target := T.mem_target b i (by rw [GWMemoir.norm_expPolar]; exact T.exp_le_one h1)
  have h3 : nkPt Φ R b i q ∈ ccap (Φ b i) (pos b (R i) q).1 := (polar_mem_ccap ht).2 le_rfl
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T.cap_node h1 (by linarith [T.le i']) h3 h)
  exact absurd ((polar_mem_ccap ht).1 h) (not_le.2 h2)

omit T in
lemma chart_inj {b : Bool} {i : 𝒩} {p p' : (Y (c i)).S} (hp : p ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1) (hp' : p' ∈ (𝒟 (c i)).cdisk (pairNode x b i) 1) (e : (𝒟 (c i)).chart (pairNode x b i) p = (𝒟 (c i)).chart (pairNode x b i) p') : p = p' :=
  ((𝒟 (c i)).chart (pairNode x b i)).injOn hp.1 hp'.1 e

/-- **The glued surface satisfies the conditions `NeckGlue`**: the points with weights are carried over, the frames are at punctures, and they are defined for `s > R_i - 6`. -/
theorem neckGlue {W' : EndSystem (𝒟.glued a hk)} (G : GlueEnds hk W W') (x_mem : ∀ b i, (Φ b i).x ∈ W.Γ) (sub : ∀ b i, cap (Φ b i) (R i - 6) ⊆ (Φ b i).U) :
    NeckGlue (X := srcK k) (X' := 𝒟.glued a hk) W' (𝒟.proj a hk) (𝒟.dom a) Φ R := by
  have h7 := T.le
  have hpos : ∀ {i} {q : ℝ × ℝ}, |q.1| < 6 → ∀ b, 0 ≤ (pos b (R i) q).1 := fun {i} {q} hq b => by linarith [NeckGlue.lt_pos (R := R) (i := i) hq b, h7 i]
  have hlt : ∀ {i} {q : ℝ × ℝ}, |q.1| < 6 → |q.1| < R i := fun {i} {q} hq => by linarith [h7 i]
  have hcap : ∀ {i} {q : ℝ × ℝ} b, 0 ≤ (pos b (R i) q).1 → nkPt Φ R b i q ∈ ccap (Φ b i) 0 := fun {i} {q} b h => (polar_mem_ccap (T.mem_target b i (by rw [GWMemoir.norm_expPolar]; exact T.exp_le_one h))).2 h
  exact {
    cover := isHolCover_proj hk
    pts := G.pts
    w := G.w
    Γ := G.Γ
    D := G.D
    x_mem := x_mem
    mem := fun b i p hp => T.mem_target b i (by rw [GWMemoir.norm_expPolar]; exact T.exp_le_one (by linarith [h7 i]))
    sub := sub
    sep := fun b i b' i' h => disjoint_left.2 fun y hy hy' => h (T.cap_node (s := R i - 6) (s' := R i' - 6) (by linarith [h7 i]) (by linarith [h7 i']) ⟨hy.1, hy.2.le⟩ ⟨hy'.1, hy'.2.le⟩)
    outer_sub := T.outer_subset
    ring_sub := fun i q hq => (T.glue_pt i (hlt hq) true).mem_dom
    glue := fun i q hq => (T.glue_pt i (hlt hq) true).proj_eq hk
    inj := fun y hy z hz e => by
      rcases (MultiDisks.proj_eq_iff hk (T.outer_subset hy) (T.outer_subset hz)).1 e with h | h
      · exact h
      · exfalso
        obtain ⟨b, i, p, p', h1, h2, rfl, rfl, h3⟩ := T.rel_cases h
        have h4 := congrArg (fun z : ℂ => ‖z‖) h3
        beta_reduce at h4
        rw [norm_mul, T.norm_at, show -2 * Real.pi * (2 * R i) = -2 * Real.pi * R i + -2 * Real.pi * R i by ring, Real.exp_add] at h4
        have h5 : Real.exp (-2 * Real.pi * R i) ≤ Real.exp (-2 * Real.pi * (R i - 1)) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        have h6 := Real.exp_pos (-2 * Real.pi * R i)
        have n1 := not_le.1 fun h => hy b i ((T.mem_ccap_iff h1).2 h)
        have n2 := not_le.1 fun h => hz (!b) i ((T.mem_ccap_iff h2).2 h)
        exact absurd h4 (mul_lt_mul'' (h5.trans_lt n1) (h5.trans_lt n2) h6.le h6.le).ne'
    inj_ring := by
      rintro i _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
      rcases (MultiDisks.proj_eq_iff hk (T.glue_pt i (hlt hq) true).mem_dom (T.glue_pt i (hlt hq') true).mem_dom).1 e with h | h
      · exact h
      · exfalso
        obtain ⟨b, j, p, p', h1, h2, e1, e2, -⟩ := T.rel_cases h
        obtain ⟨u, u1, u2, -⟩ := T.nk_disc true i q (hpos hq true)
        obtain ⟨v, v1, v2, -⟩ := T.nk_disc true i q' (hpos hq' true)
        have a1 := T.inj _ _ _ _ (node_eq u1 h1 (u2.symm.trans e1))
        have a2 := T.inj _ _ _ _ (node_eq v1 h2 (v2.symm.trans e2))
        have a3 := (Prod.ext_iff.1 a1).1.symm.trans (Prod.ext_iff.1 a2).1
        cases b <;> exact absurd a3 (by simp)
    outer_ring := fun i q hq y hy e => by
      rcases (MultiDisks.proj_eq_iff hk (T.outer_subset hy) (T.glue_pt i (hlt hq) true).mem_dom).1 e with h | h
      · exact ⟨true, h⟩
      · refine ⟨false, ?_⟩
        obtain ⟨b, j, p, p', h1, h2, rfl, e2, h3⟩ := T.rel_cases h
        obtain ⟨b', j', u, u', u1, u2, e3, e4, u3⟩ := T.rel_cases (T.glue_pt i (hlt hq) true)
        have c1 := node_eq h2 u1 (e2.symm.trans e3)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T.inj _ _ _ _ c1)
        have e5 : p' = u := sigma_mk_injective (β := fun c => (Y c).S) (e2.symm.trans e3)
        subst e5
        simp only [Bool.not_not] at u2 u3 e4
        refine Eq.trans ?_ e4.symm
        have e6 : p = u' := by
          refine chart_inj h1 u2 (mul_right_cancel₀ (b := (𝒟 (c j)).chart (pairNode x (!b) j) p') (fun h0 => ?_) ?_)
          · rw [h0, mul_zero] at h3; exact T.at_ne b j h3.symm
          · rw [h3, mul_comm, u3, ← partner_node, PlumbingPar.at_partner]
        rw [e6]
    ring_ring := fun i i' q q' hne hq hq' e => by
      obtain ⟨u, u1, u2, -⟩ := T.nk_disc true i q (hpos hq true)
      obtain ⟨v, v1, v2, -⟩ := T.nk_disc true i' q' (hpos hq' true)
      rcases (MultiDisks.proj_eq_iff hk (T.glue_pt i (hlt hq) true).mem_dom (T.glue_pt i' (hlt hq') true).mem_dom).1 e with h | h
      · exact hne (Prod.ext_iff.1 (T.inj _ _ _ _ (node_eq u1 v1 (u2.symm.trans (h.trans v2))))).2
      · obtain ⟨b, j, p, p', h1, h2, e1, e2, -⟩ := T.rel_cases h
        have a1 := T.inj _ _ _ _ (node_eq u1 h1 (u2.symm.trans e1))
        have a2 := T.inj _ _ _ _ (node_eq v1 h2 (v2.symm.trans e2))
        exact hne ((Prod.ext_iff.1 a1).2.trans (Prod.ext_iff.1 a2).2.symm)
    surj := fun ζ => by
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
      by_cases ho : y ∈ outer (X := srcK k) Φ R
      · exact Or.inl ⟨y, ho, rfl⟩
      · obtain ⟨b, i, hc⟩ : ∃ b i, (y : (srcK k).S) ∈ ccap (Φ b i) (R i - 1) := by
          by_contra h; push Not at h; exact ho h
        obtain ⟨q, rfl, h1, h2⟩ := T.ccap_ne hc hy
        by_cases hq : |q.1| < 6
        · refine Or.inr ⟨i, q, hq, ?_⟩
          cases b
          · exact (T.glue_pt i (hlt hq) true).proj_eq hk
          · rfl
        · have e : 6 ≤ (bif b then q.1 else -q.1) ∧ (bif b then q.1 else -q.1) < R i := by
            cases b
            · change R i - 1 ≤ R i - q.1 at h1
              change R i - q.1 < 2 * R i at h2
              refine ⟨?_, by change -q.1 < _; linarith⟩
              rcases le_abs.1 (not_lt.1 hq) with h | h
              · linarith
              · exact h
            · change R i - 1 ≤ q.1 + R i at h1
              change q.1 + R i < 2 * R i at h2
              refine ⟨?_, by change q.1 < _; linarith⟩
              rcases le_abs.1 (not_lt.1 hq) with h | h
              · exact h
              · linarith
          have hq2 : |q.1| < R i := by
            cases b
            · obtain ⟨e1, e2⟩ := e; change 6 ≤ -q.1 at e1; change -q.1 < R i at e2; exact abs_lt.2 ⟨by linarith, by linarith⟩
            · obtain ⟨e1, e2⟩ := e; change 6 ≤ q.1 at e1; change q.1 < R i at e2; exact abs_lt.2 ⟨by linarith, by linarith⟩
          refine Or.inl ⟨nkPt Φ R (!b) i q, T.nk_outer ?_ ?_, ((T.glue_pt i hq2 b).proj_eq hk).symm⟩
          · cases b
            · obtain ⟨e1, e2⟩ := e; change -q.1 < R i at e2; change 0 ≤ q.1 + R i; linarith
            · obtain ⟨e1, e2⟩ := e; change q.1 < R i at e2; change 0 ≤ R i - q.1; linarith
          · cases b
            · obtain ⟨e1, e2⟩ := e; change 6 ≤ -q.1 at e1; change q.1 + R i < R i - 1; linarith
            · obtain ⟨e1, e2⟩ := e; change 6 ≤ q.1 at e1; change R i - q.1 < R i - 1; linarith }

end DiskFrames

end SFT.Orientation
