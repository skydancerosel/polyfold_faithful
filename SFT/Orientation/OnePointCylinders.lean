import SFT.Orientation.CurveCylinderOr
import SFT.Orientation.DividedVariations
import SFT.Orientation.FloorIndep
import SFT.Orientation.CentreRelated
import SFT.Building.PiecesNearWalkFix

/-!
# Trivial cylinders of a floor with one constraint point

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

A chart may have several additional points on a trivial cylinder, for example the points of an orbit of a group of automorphisms. For the orientation of a floor it suffices to keep all points off the trivial cylinders and one point on each of them. This file has the facts on the surface with these points.

* `FloorLevels.cylPart`: the partition of a floor into the components which are not trivial cylinders (`true`) and the trivial cylinders (`false`).
* `holFields_eq_bot_of_comp`: on the surface with fewer points there are no holomorphic vector fields.
* `mk_eq_zero_of_comp`, **`exists_domainVar_cyl`**: there are families of variations of `j` which are divided with respect to this partition; the variations on the trivial cylinders are `0`.
* `PointCon.sub`: fewer constraints. `exists_onePoint`: the choice of the points.
* `OrbitData.IsCylOf`: a component is a cylinder `(T s + c, γ (k t))`, with aligned markers over bad orbits. **`isCylUnion_of_isCylOf`**: the hypothesis `IsCylUnion` for a part of a surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

/-! ## 1. Spheres with three points -/

section Comp

variable {X : NodedSurface} {S Z Z' : Set X.S}

variable (S Z) in
/-- **The components of `S` are spheres with three points of `Z`.** -/
def IsThreePt : Prop := ∀ y ∈ S, SimplyConnectedSpace (connectedComponent y) ∧ (Z ∩ connectedComponent y).ncard = 3

/-- On such a component there are no variations and no holomorphic vector fields. -/
theorem IsThreePt.comp [Nonempty X.S] (h : IsThreePt S Z) {y : X.S} (hy : y ∈ S) :
    Subsingleton (General.H1 (compX X.conn (ConnectedComponents.mk (α := X.conn.S) y)).j ((compι X.conn (ConnectedComponents.mk (α := X.conn.S) y)).f ⁻¹' Z)) ∧
      holFields (compX X.conn (ConnectedComponents.mk (α := X.conn.S) y)).j ((compι X.conn (ConnectedComponents.mk (α := X.conn.S) y)).f ⁻¹' Z) = ⊥ := by
  set C := ConnectedComponents.mk (α := X.conn.S) y with hC
  obtain ⟨h1, h2⟩ := h y hy
  have e0 : connectedComponent (Quotient.out C : X.conn.S) = connectedComponent (α := X.conn.S) y := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hsc : SimplyConnectedSpace (connectedComponent (Quotient.out C : X.conn.S)) := e0 ▸ h1
  have : ConnectedSpace (NodedSurface.ofNodal (compX X.conn C)).S := inferInstanceAs (ConnectedSpace (compX X.conn C).S)
  have hn : ((compι X.conn C).f ⁻¹' Z).ncard = 3 := by
    rw [← ncard_image_of_injective _ (compι X.conn C).inj, ← h2]
    refine congrArg ncard (ext fun z => ⟨?_, fun hz => ?_⟩)
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, ConnectedComponents.coe_eq_coe'.1 (mk_compι w)⟩
    · obtain ⟨w, rfl⟩ := mem_range_compι.2 (ConnectedComponents.coe_eq_coe'.2 hz.2 : ConnectedComponents.mk (α := X.conn.S) z = C)
      exact ⟨w, hz.1, rfl⟩
  exact ⟨subsingleton_H1_of_sphere (X := NodedSurface.ofNodal (compX X.conn C)) hsc hn, NodedSurface.holFields_eq_bot (X := NodedSurface.ofNodal (compX X.conn C)) (finite_of_ncard_pos (hn ▸ by norm_num)) (hn.ge.trans (Nat.le_add_left _ _))⟩

/-- **Fewer points on such components**: if there are no holomorphic vector fields for `Z`, there are none for `Z'`, which agrees with `Z` off `S`. -/
theorem holFields_eq_bot_of_comp [Nonempty X.S] (h : IsThreePt S Z') (hZ : ∀ x ∈ Z, x ∉ S → x ∈ Z') (hol : holFields X.j Z = ⊥) : holFields X.j Z' = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun ξ hξ => (Submodule.eq_bot_iff _).1 hol ξ ⟨⟨hξ.1.1, fun x hx => by
    by_cases hS : x ∈ S
    · obtain ⟨w, hw⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk (α := X.conn.S) x = ConnectedComponents.mk (α := X.conn.S) x)
      rw [← hw]
      exact holField_eq_zero_of_emb (compι X.conn _) (Z := Z') (fun _ h => h) (h.comp hS).2 hξ w
    · exact hξ.1.2 x (hZ x hx hS)⟩, hξ.2⟩

/-- **A form with support in `S` has the class `0`.** -/
theorem mk_eq_zero_of_comp [Nonempty X.S] (h : IsThreePt S Z) {A : Omega01 X.j} (hA : ∀ x ∉ S, A.val x = 0) (hS : IsClopen S) : General.H1.mk X.j Z A = 0 := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : LocallyConnectedSpace X.conn.S := this
  have hb := SFT.bijective_pullH (X := X.conn) (Z := fun C : ConnectedComponents X.conn.S => compX X.conn C) (k := X.j) (k' := fun C => (compX X.conn C).j) (fun C => compι X.conn C)
    (fun x => ⟨_, mem_range_compι.2 (rfl : ConnectedComponents.mk (α := X.conn.S) x = _)⟩) (fun C C' y y' e => (mk_compι y).symm.trans ((congrArg ConnectedComponents.mk e).trans (mk_compι y'))) (P := Z) (P' := fun C => (compι X.conn C).f ⁻¹' Z) (fun _ => rfl) (fun _ _ h => h)
  refine hb.1 (funext fun C => ?_)
  refine Eq.trans ?_ (map_zero _).symm
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
  by_cases hy : y ∈ S
  · exact (h.comp hy).1.elim _ _
  · have e : (compι X.conn (ConnectedComponents.mk (α := X.conn.S) y)).pullΩ A = 0 := Omega01.ext fun w v => by
      have h1 : (compι X.conn (ConnectedComponents.mk (α := X.conn.S) y)).f w ∉ S := fun h' => hy (hS.connectedComponent_subset h' (ConnectedComponents.coe_eq_coe'.1 (mk_compι w).symm))
      exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (HolEmb.pullΩ_eq_zero (compι X.conn (ConnectedComponents.mk (α := X.conn.S) y)) (hA _ h1))
    exact (congrArg (General.H1.mk _ _) e).trans (map_zero _)

end Comp

/-! ## 2. The partition -/

section Part

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] (𝓁 : FloorLevels W I)

open Classical in
/-- **The partition into the components which are not trivial cylinders** (`true`) **and the trivial cylinders** (`false`). -/
def FloorLevels.cylPart : W.Partition Bool where
  U i := ⟨{x | decide (x ∉ 𝓁.cyl) = i}, by
    cases i
    · simpa using 𝓁.cyl_clopen.2
    · simp only [decide_eq_true_eq]; exact 𝓁.cyl_clopen.compl.2⟩
  closed i := by
    cases i
    · simpa using 𝓁.cyl_clopen.1
    · simp only [decide_eq_true_eq]; exact 𝓁.cyl_clopen.compl.1
  sat i x y hxy hx := (decide_eq_decide.2 (not_congr (𝓁.cyl_pair x y hxy))).symm.trans hx
  cover x := ⟨_, rfl, fun _ h => h.symm⟩

theorem FloorLevels.mem_cylPart_false {x : X.S} : x ∈ 𝓁.cylPart.U false ↔ x ∈ 𝓁.cyl := by
  classical exact decide_eq_false_iff_not.trans not_not

theorem FloorLevels.mem_cylPart_true {x : X.S} : x ∈ 𝓁.cylPart.U true ↔ x ∉ 𝓁.cyl := by
  classical exact decide_eq_true_iff

theorem FloorLevels.anchor_cylPart (k : I) (x : X.S) (hx : x ∈ 𝓁.Υ k) : x ∈ 𝓁.cylPart.U true := 𝓁.mem_cylPart_true.2 (𝓁.cyl_anchor k x hx)

/-- **Variations which are `0` on the trivial cylinders**: there is a family of variations which is divided with respect to the partition, and its part on the trivial cylinders is `0`, if these have three points of `Z`. -/
theorem exists_domainVar_cyl [Nonempty X.S] {Z : Set X.S} (hZ : Z.Finite) (h : IsThreePt 𝓁.cyl Z) :
    ∃ (d : ℕ) (𝒱 : DomainVar X.j Z (EuclideanSpace ℝ (Fin d))), 𝒱.IsDivided 𝓁.cylPart ∧ Subsingleton (𝒱.partV 𝓁.cylPart false) := by
  obtain ⟨d, ⟨𝒱₀⟩⟩ := exists_domainVar (X := X) hZ
  obtain ⟨𝒱, h1, -⟩ := 𝒱₀.exists_divided 𝓁.cylPart
  refine ⟨d, 𝒱, h1, ⟨fun v w => ?_⟩⟩
  have key : ∀ v : 𝒱.partV 𝓁.cylPart false, v = 0 := fun v => Subtype.ext (𝒱.bij.1 (by
    change General.H1.mk X.j Z (𝒱.A v) = General.H1.mk X.j Z (𝒱.A 0)
    rw [map_zero, mk_eq_zero_of_comp h (fun x hx => (𝒱.mem_partV 𝓁.cylPart).1 v.2 x fun h' => hx (𝓁.mem_cylPart_false.1 h')) 𝓁.cyl_clopen]
    exact (map_zero (imDbar X.j Z).mkQ).symm))
  rw [key v, key w]

end Part

/-! ## 3. Fewer constraints -/

section Sub

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] {I : Type} [Fintype I] {𝓁 : FloorLevels W I} {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N)

/-- **The constraints at the points `z_p` with `s (p)`.** -/
def PointCon.sub (s : P → Prop) : PointCon 𝓁 ι {p // s p} fun p => N p.1 where
  pt p := 𝒦.pt p.1
  inj _ _ e := Subtype.ext (𝒦.inj e)
  off p := 𝒦.off p.1
  anchor p := 𝒦.anchor p.1
  L p := 𝒦.L p.1
  inv p := 𝒦.inv p.1

/-- **The choice of the points**: all points off the trivial cylinders, and one point on each trivial cylinder. -/
theorem PointCon.exists_onePoint (h : ∀ y ∈ 𝓁.cyl, ∃ p, 𝒦.pt p ∈ connectedComponent y) : ∃ s : P → Prop, (∀ p, 𝒦.pt p ∉ 𝓁.cyl → s p) ∧ ∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y := by
  classical
  rcases 𝓁.cyl.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · exact ⟨fun _ => True, fun _ _ => trivial, fun y hy => absurd hy (h0 ▸ notMem_empty y)⟩
  have : Nonempty P := ⟨(h y₀ hy₀).choose⟩
  choose! f hf using h
  have h1 : ∀ {x y : X.S}, x ∈ connectedComponent y → y ∈ 𝓁.cyl → x ∈ 𝓁.cyl := fun hx hy => 𝓁.cyl_clopen.connectedComponent_subset hy hx
  let g : X.S → P := fun y => f (Quotient.out (ConnectedComponents.mk y))
  have h2 : ∀ y, connectedComponent (Quotient.out (ConnectedComponents.mk y) : X.S) = connectedComponent y := fun y => ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have h3 : ∀ y ∈ 𝓁.cyl, 𝒦.pt (g y) ∈ connectedComponent y := fun y hy => h2 y ▸ hf _ (h1 (h2 y ▸ mem_connectedComponent) hy)
  have h4 : ∀ {x y : X.S}, x ∈ connectedComponent y → g x = g y := fun hx => congrArg (fun C => f (Quotient.out C)) (ConnectedComponents.coe_eq_coe'.2 hx)
  refine ⟨fun p => 𝒦.pt p ∉ 𝓁.cyl ∨ p = g (𝒦.pt p), fun p hp => Or.inl hp, fun y hy => ⟨g y, ⟨Or.inr (h4 (h3 y hy)).symm, h3 y hy⟩, ?_⟩⟩
  rintro p ⟨hp, hp'⟩
  rw [hp.resolve_left (not_not.2 (h1 hp' hy)), h4 hp']

variable {𝒦} in
/-- With the points `Z₀` on each trivial cylinder and one constraint point there are three points. -/
theorem isThreePt_sub {s : P → Prop} (hs : ∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y) {Z₀ : Set X.S} (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hsc : ∀ y ∈ 𝓁.cyl, SimplyConnectedSpace (connectedComponent y) ∧ (Z₀ ∩ connectedComponent y).ncard = 2) :
    IsThreePt 𝓁.cyl (Z₀ ∪ range (𝒦.sub s).pt) := fun y hy => ⟨(hsc y hy).1, by
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := hs y hy
  have e : (Z₀ ∪ range (𝒦.sub s).pt) ∩ connectedComponent y = insert (𝒦.pt p) (Z₀ ∩ connectedComponent y) := ext fun x => by
    constructor
    · rintro ⟨hx | ⟨q, rfl⟩, hx'⟩
      · exact Or.inr ⟨hx, hx'⟩
      · exact Or.inl (congrArg 𝒦.pt (h3 q.1 ⟨q.2, hx'⟩))
    · rintro (rfl | ⟨hx, hx'⟩)
      · exact ⟨Or.inr ⟨⟨p, h1⟩, rfl⟩, h2⟩
      · exact ⟨Or.inl hx, hx'⟩
  rw [e, ncard_insert_of_notMem (fun h' => hP p h'.1) (finite_of_ncard_pos (by rw [(hsc y hy).2]; norm_num)), (hsc y hy).2]⟩

end Sub

/-! ## 4. The cylinders -/

section Cyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q}

/-- **The component with the positive puncture `p` and the negative puncture `n'` is a cylinder `(T s + c, γ (k t))`** in some coordinates `φ`, `1/φ`; it has no other points of `W`, the weights at the two punctures agree, and over a bad orbit the two markers are aligned. -/
structure OrbitData.IsCylOf (𝒪 : OrbitData W J a u) (p n' : W.Γ) : Prop where
  ne : p ≠ n'
  neg : n'.1 ∈ connectedComponent p.1
  pts : ∀ y ∈ W.pts, y ∈ connectedComponent p.1 → y = p.1 ∨ y = n'.1
  cyl : ∃ φ φ', X.IsCylCoord p.1 n'.1 φ φ' ∧ ∃ γ ∈ (𝒪.P p).reps, ∃ c : ℝ, ∀ r : ℝ × ℝ, a (X.polar φ r) = (𝒪.P p).T * r.1 + c ∧ u (X.polar φ r) = γ.1 (((𝒪.P p).k * r.2 : ℝ) : S¹)
  weight : ∀ m, W.w m p.1 = W.w m n'.1
  mark : IsBad H (𝒪.P p) → 𝒪.IsAligned p n'

/-- **A part of a surface which consists of such cylinders, with one point on each.** -/
theorem isCylUnion_of_isCylOf {𝒪 : OrbitData W J a u} {I : Type} [Fintype I] (𝒰 : W.Partition I) {i : I} {C : Type} {p n' : C → W.Γ} {z : C → X.S} (hC : ∀ q, 𝒪.IsCylOf (p q) (n' q)) (hcov : ∀ x ∈ 𝒰.U i, ∃ q, x ∈ connectedComponent (p q).1)
    (hdisj : ∀ q q', (p q').1 ∈ connectedComponent (p q).1 → q = q') (hmem : ∀ q, z q ∈ connectedComponent (p q).1) (hoff : ∀ q, z q ∉ W.pts) {p₁ n₁ : C → (𝒰.sys i).Γ} {z₁ : C → (𝒰.surf i).S}
    (e1 : ∀ q, 𝒰.val i (p₁ q).1 = (p q).1) (e2 : ∀ q, 𝒰.val i (n₁ q).1 = (n' q).1) (e3 : ∀ q, 𝒰.val i (z₁ q) = z q) : IsCylUnion (𝒰.orbits 𝒪 i) p₁ n₁ z₁ := by
  have g1 : ∀ q, Partition.IsSplit.pt 𝒰 i (p₁ q) = p q := fun q => Subtype.ext (e1 q)
  have gP : ∀ q, (𝒰.orbits 𝒪 i).P (p₁ q) = 𝒪.P (p q) := fun q => congrArg 𝒪.P (g1 q)
  have hne : ∀ q, p₁ q ≠ n₁ q := fun q e => (hC q).ne (Subtype.ext ((e1 q).symm.trans ((congrArg (fun x : (𝒰.sys i).Γ => 𝒰.val i x.1) e).trans (e2 q))))
  have hcc : ∀ x y : (𝒰.surf i).S, x ∈ connectedComponent y ↔ 𝒰.val i x ∈ connectedComponent (𝒰.val i y) := fun x y => mem_connectedComponent_part
  refine ⟨fun x => ?_, fun q q' h => ?_, fun y hy => ?_, hne, fun q => ?_, fun q => ?_, fun q m => ?_, fun q => ?_, fun q => ?_, fun q h => ?_⟩
  · obtain ⟨q, hq⟩ := hcov _ (pval_mem x)
    exact ⟨q, (hcc _ _).2 (by rw [e1]; exact hq)⟩
  · have h1 := (hcc _ _).1 h
    rw [e1, e1] at h1
    exact hdisj _ _ h1
  · obtain ⟨q, hq⟩ := hcov _ (pval_mem y)
    exact ⟨q, ((hC q).pts _ ((pts_restr (𝒰.sat i)).1 hy) hq).imp (fun h => pval_injective (hU := 𝒰.closed i) (h.trans (e1 q).symm)) fun h => pval_injective (hU := 𝒰.closed i) (h.trans (e2 q).symm)⟩
  · exact (hcc _ _).2 (by rw [e1, e2]; exact (hC q).neg)
  · obtain ⟨φ, φ', h1, γ, hγ, c, h2⟩ := (hC q).cyl
    rw [← e1, ← e2] at h1
    have h3 := (hC q).neg
    rw [← e1, ← e2] at h3
    obtain ⟨k1, k2⟩ := NodedSurface.IsCylCoord.down (hU := 𝒰.closed i) h1 h3 fun e => hne q (Subtype.ext e)
    refine ⟨_, _, k1, γ, by rw [gP]; exact hγ, c, fun r => ?_⟩
    rw [gP]
    exact ⟨(congrArg a (k2 r)).trans (h2 r).1, (congrArg u (k2 r)).trans (h2 r).2⟩
  · change W.w m (𝒰.val i (p₁ q).1) = W.w m (𝒰.val i (n₁ q).1)
    rw [e1, e2]; exact (hC q).weight m
  · rw [gP]; exact fun hb => ((hC q).mark hb).restr 𝒰 (g1 q) (Subtype.ext (e2 q)) (hC q).neg (hne q)
  · exact (hcc _ _).2 (by rw [e1, e3]; exact hmem _)
  · exact hoff q (e3 q ▸ (pts_restr (𝒰.sat i)).1 h)

end Cyl

end SFT
