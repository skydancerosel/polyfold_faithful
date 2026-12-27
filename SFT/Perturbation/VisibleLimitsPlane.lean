import SFT.Building.NoEscape
import SFT.Perturbation.EndDepth
import GWMemoir.General.DiskStructureExists

/-!
# Visible limits, 1: convergence off the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1; HWZ, Memoirs AMS 248, no. 1179, Appendix 5.2.

`B_n → B` and `B'_n → B'` are convergent sequences of buildings, and `f_n` are isomorphisms of the domains of `B_n` and `B'_n`, along which the maps agree off sets `S_n`. No sequence near a point of `B` which is not a puncture meets `S_n`; so `S_n` is hidden in the ends of `B`. The maps are not compared in the
long necks of `B`.

If `f_n` maps a neighbourhood of a point `q` of `B` to one point, node or puncture of `B'`, then `f_n⁻¹` has as limit a holomorphic embedding of a cylinder into the component of `q`. The values of `a'_n` along this cylinder stay in a bounded interval. The level function of `B_n` has, near the punctures of `B`, values near
`0` and `1`, and off the punctures it is the one of `B'_n`; since the cylinder is connected, its points do not enter the ends of `B`, and there the maps agree. So the argument for isomorphisms of buildings applies.

* `VisSeq`: the data; an example is `BuildingLim.exists_visSeq_refl` (in `VisibleLimitsGlue.lean`).
* `EndCoord`: coordinates at nodes, punctures and other points, in one form.
* `VisSeq.visible`: connected families with bounded levels, which start off the ends, stay there.
* **`VisSeq.isTrivialCyl_of_near`**: if `f_n` collapses a neighbourhood of `q`, the component of `q` is a trivial cylinder, and the point is a puncture of `B'`.
* `VisSeq.alternative`: convergence or escape.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

open BuildingData BuildingLim

/-! ## 1. Coordinates at the end points and at the other points -/

section Coord

variable {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Finite I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {B : BuildingData H (NodedSurface.sigma X)}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}

/-- **Coordinates `W_n` near the point `x`**, which vanish at special points only, and along which `a_n` grows by `θ log |W_n|`. -/
structure EndCoord (Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c) (Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))) (c : I) (x : (X c).S) (W : ∀ n, OpenPartialHomeomorph (Z n c).S ℂ) (θ : ℝ) : Prop where
  hol : ∀ᶠ n in 𝒰, P1soHolChart (Z n c) (W n)
  near : ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, t n ∈ (W n).source) ∧ Tendsto (fun n => W n (t n)) 𝒰 (𝓝 0)
  exp : ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, W n (t n) ≠ 0) → ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) →
    (∀ᶠ n in 𝒰, W n (t n) * Complex.exp (ζ n) ∈ (W n).target) ∧ Near (Φ c) (fun n => (W n).symm (W n (t n) * Complex.exp (ζ n))) x
  special : ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, W n (t n) ≠ 0) → ∀ᶠ n in 𝒰, t n ∉ General.nodalPts (Z n c) ∧ inc (Z n) c (t n) ∉ (Bn n).free
  a : ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, W n (t n) ≠ 0) → ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) →
    Tendsto (fun n => (Bn n).a (inc (Z n) c ((W n).symm (W n (t n) * Complex.exp (ζ n)))) - (Bn n).a (inc (Z n) c (t n))) 𝒰 (𝓝 (θ * z.re))

variable (L : BuildingLim Φ B Bn) {c : I} {x : (X c).S}
include L

/-- The coordinates at the nodes, the interfaces and the free punctures. -/
theorem BuildingLim.endCoord (hB : B.IsShape) (hfin : B.free.Finite) (hx : IsEndPt B c x) : ∃ θ, (inc X c x ∉ B.punct → θ = 0) ∧ EndCoord Φ Bn c x (L.V c x) θ := by
  obtain ⟨θ, hθ⟩ := L.near_a hB hfin hx
  by_cases hp : inc X c x ∈ B.punct
  · exact ⟨θ, fun h => absurd hp h, L.V_holChart hx, fun t ht => L.near_V hx ht, fun t ht h0 ζ z hζ => L.near_exp hx ht h0 hζ, fun t ht h0 => L.near_notMem hfin hx ht h0, hθ⟩
  · refine ⟨0, fun _ => rfl, L.V_holChart hx, fun t ht => L.near_V hx ht, fun t ht h0 ζ z hζ => L.near_exp hx ht h0 hζ, fun t ht h0 => L.near_notMem hfin hx ht h0, fun t ht h0 ζ z hζ => ?_⟩
    have h3 := (L.a_near c _ x hp (L.near_exp hx ht h0 hζ).2).sub (L.a_near c t x hp ht)
    rw [sub_self] at h3
    rw [zero_mul]
    exact h3.congr fun n => by ring

/-- **The coordinates at a point `x` which is neither nodal nor a puncture**, with `W_n = 0` at given points `b_n → x`; if `x` is a free special point, then `b_n` is the one of `B_n`. -/
theorem BuildingLim.midCoord (hfin : B.free.Finite) (hx : x ∉ General.nodalPts (X c)) (hp : inc X c x ∉ B.punct) {b : ∀ n, (Z n c).S} (hb : (Φ c).Lim b x)
    (hbf : inc X c x ∈ B.free → ∀ᶠ n in 𝒰, b n = L.tr n c x) :
    EndCoord Φ Bn c x (fun n => (Φ c).coords x n ≫ₕ (Homeomorph.subRight ((Φ c).coords x n (b n))).toOpenPartialHomeomorph) 0 := by
  obtain ⟨m1, m2, m3, m4⟩ := (Φ c).coord_hol x hx
  have hs0 : ((Φ c).coord x).symm 0 = x := by rw [← m3, ((Φ c).coord x).left_inv m2]
  have hlim : ∀ t, Near (Φ c) t x → (∀ᶠ n in 𝒰, t n ∈ ((Φ c).coords x n).source) ∧ Tendsto (fun n => (Φ c).coords x n (t n)) 𝒰 (𝓝 0) := fun t ht =>
    (Φ c).coords_lim x hx 0 (mem_ball_self one_pos) t (hs0.symm ▸ ht.lim hx)
  obtain ⟨hb1, hb2⟩ := hlim b (Or.inl hb)
  have happ : ∀ n y, ((Φ c).coords x n ≫ₕ (Homeomorph.subRight ((Φ c).coords x n (b n))).toOpenPartialHomeomorph) y = (Φ c).coords x n y - (Φ c).coords x n (b n) := fun n y => rfl
  have hsym : ∀ n w, ((Φ c).coords x n ≫ₕ (Homeomorph.subRight ((Φ c).coords x n (b n))).toOpenPartialHomeomorph).symm w = ((Φ c).coords x n).symm (w + (Φ c).coords x n (b n)) := fun n w => rfl
  have hsrc : ∀ n y, y ∈ ((Φ c).coords x n ≫ₕ (Homeomorph.subRight ((Φ c).coords x n (b n))).toOpenPartialHomeomorph).source ↔ y ∈ ((Φ c).coords x n).source := fun n y => by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have htar : ∀ n w, w ∈ ((Φ c).coords x n ≫ₕ (Homeomorph.subRight ((Φ c).coords x n (b n))).toOpenPartialHomeomorph).target ↔ w + (Φ c).coords x n (b n) ∈ ((Φ c).coords x n).target := fun n w => by
    rw [OpenPartialHomeomorph.trans_target]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hexp : ∀ t, Near (Φ c) t x → ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => ((Φ c).coords x n (t n) - (Φ c).coords x n (b n)) * Complex.exp (ζ n) + (Φ c).coords x n (b n)) 𝒰 (𝓝 0) := fun t ht ζ z hζ => by
    have h1 := (((hlim t ht).2.sub hb2).mul ((Complex.continuous_exp.tendsto z).comp hζ)).add hb2
    simpa using h1
  have hexp2 : ∀ t, Near (Φ c) t x → ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) →
      Near (Φ c) (fun n => ((Φ c).coords x n).symm (((Φ c).coords x n (t n) - (Φ c).coords x n (b n)) * Complex.exp (ζ n) + (Φ c).coords x n (b n))) x := fun t ht ζ z hζ => by
    have h1 := (Φ c).lim_coords x hx 0 (mem_ball_self one_pos) _ (hexp t ht ζ z hζ)
    rw [hs0] at h1
    exact Or.inl h1
  refine ⟨?_, fun t ht => ⟨?_, ?_⟩, fun t ht _ ζ z hζ => ⟨?_, hexp2 t ht ζ z hζ⟩, fun t ht h0 => Filter.Eventually.and ?_ ?_, fun t ht _ ζ z hζ => ?_⟩
  · filter_upwards [(Φ c).coords_hol x hx] with n h
    have h2 : ∀ z, HasDerivAt (fun w : ℂ => w - (Φ c).coords x n (b n)) 1 z := fun z => (hasDerivAt_id z).sub_const _
    exact holChart_comp h.1 (fun z _ => (h2 z).differentiableAt.differentiableWithinAt) fun z _ => by
      change deriv (fun w : ℂ => w - (Φ c).coords x n (b n)) z ≠ 0
      rw [(h2 z).deriv]; exact one_ne_zero
  · exact (hlim t ht).1.mono fun n h => (hsrc n _).2 h
  · have h1 := (hlim t ht).2.sub hb2
    rw [sub_self] at h1
    exact h1
  · filter_upwards [(Φ c).coords_hol x hx, (hexp t ht ζ z hζ).eventually (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos))] with n h1 h2
    exact (htar n _).2 (h1.2 h2)
  · exact lim_notMem_nodal (ht.lim hx)
  · by_contra hcon
    have h1 : ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∈ (Bn n).free := (Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h
    obtain ⟨z, hz, h2, h3, -⟩ := L.free_const hfin h1
    obtain rfl := (Φ c).lim_unique h2 (ht.lim hx)
    obtain ⟨n, k1, k2, k3⟩ := (h3.and ((hbf hz).and h0)).exists
    exact k3 (by rw [happ, k1, k2, sub_self])
  · have h3 := (L.a_near c _ x hp (hexp2 t ht ζ z hζ)).sub (L.a_near c t x hp ht)
    rw [sub_self] at h3
    rw [zero_mul]
    exact h3.congr fun n => by rw [hsym, happ]; ring

end Coord

/-! ## 2. Isomorphisms of the domains along which the maps agree off the ends -/

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}

/-- **Isomorphisms `f_n` of the domains of `B_n` and `B'_n`, along which the maps agree off `S_n`**, where `S_n` is hidden in the ends of `B`. The pieces are labelled by `J`, and the free special points of every piece by `Fin (m j)`, such that `f_n` preserves the labels. -/
structure VisSeq (κ : ℕ) (δ : OrbitsStar H → ℝ) (L : BuildingLim Φ B Bn) (L' : BuildingLim Φ' B' Bn') (J : Type) where
  isBuilding : B.IsBuilding κ δ
  isBuilding' : B'.IsBuilding κ δ
  three_le : 3 ≤ κ
  pos : ∀ o, 0 < δ o
  isBuildingN : ∀ n, (Bn n).IsBuilding κ δ
  isShape' : ∀ n, (Bn' n).IsShape
  p : J ≃ I
  p' : J ≃ I'
  f : ∀ n, (NodedSurface.sigma (Z n)).Iso (NodedSurface.sigma (Z' n))
  φ : ∀ n j, (Z n (p j)).Iso (Z' n (p' j))
  f_inc : ∀ n j y, (f n).φ (inc (Z n) (p j) y) = inc (Z' n) (p' j) ((φ n j).φ y)
  hid : ∀ n, Set (NodedSurface.sigma (Z n)).S
  agree : ∀ n, AgreesAlong (f n) (Bn n) (Bn' n) (hid n)
  seen : ∀ c t x, inc X c x ∉ B.punct → Near (Φ c) t x → ∀ᶠ n in 𝒰, inc (Z n) c (t n) ∉ hid n
  m : J → ℕ
  μ : ∀ j, Fin (m j) ↪ (X (p j)).S
  μ' : ∀ j, Fin (m j) ↪ (X' (p' j)).S
  mem_μ : ∀ j z, z ∈ range (μ j) ↔ inc X (p j) z ∈ B.free
  mem_μ' : ∀ j z, z ∈ range (μ' j) ↔ inc X' (p' j) z ∈ B'.free
  tr_μ : ∀ n j i, (φ n j).φ (L.tr n (p j) (μ j i)) = L'.tr n (p' j) (μ' j i)

namespace VisSeq

variable {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}
variable (S : VisSeq κ δ L L' J) {j : J}

include S in
theorem isShape (n : ι) : (Bn n).IsShape := (S.isBuildingN n).isShape

theorem μ_notMem (j : J) (i : Fin (S.m j)) : S.μ j i ∉ General.nodalPts (X (S.p j)) := fun h =>
  Set.disjoint_left.1 S.isBuilding.isShape.free_nodal ((S.mem_μ j _).1 ⟨i, rfl⟩) (nodal_piece.2 h)

theorem μ'_notMem (j : J) (i : Fin (S.m j)) : S.μ' j i ∉ General.nodalPts (X' (S.p' j)) := fun h =>
  Set.disjoint_left.1 S.isBuilding'.isShape.free_nodal ((S.mem_μ' j _).1 ⟨i, rfl⟩) (nodal_piece.2 h)

/-- The piece `j` of the first sequence, with its free special points as marked points. -/
abbrev Ψ (j : J) := L.degen (S.mem_μ j) (S.μ_notMem j)

/-- The piece `j` of the second sequence. -/
abbrev Ψ' (j : J) := L'.degen (S.mem_μ' j) (S.μ'_notMem j)

/-- The isomorphisms preserve the free special points. -/
def ψ (n : ι) (j : J) : (withMarks (Z n (S.p j)) (L.marksOf (S.mem_μ j) n) (L.marksOf_notMem (S.mem_μ j) n)).Iso
    (withMarks (Z' n (S.p' j)) (L'.marksOf (S.mem_μ' j) n) (L'.marksOf_notMem (S.mem_μ' j) n)) where
  φ := (S.φ n j).φ
  holo := (S.φ n j).holo
  marked i := S.tr_μ n j i
  nodes := (S.φ n j).nodes

theorem φ_symm (n : ι) (y : (Z' n (S.p' j)).S) : (S.φ n j).φ ((S.φ n j).symm.φ y) = y := (S.φ n j).φ.apply_symm_apply y

theorem symm_φ (n : ι) (y : (Z n (S.p j)).S) : (S.φ n j).symm.φ ((S.φ n j).φ y) = y := (S.φ n j).φ.symm_apply_apply y

/-! ### The data along the isomorphisms -/

theorem floor_φ (n : ι) (y : (Z n (S.p j)).S) : (Bn' n).floor (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).floor (inc (Z n) (S.p j) y) := by
  rw [← S.f_inc]; exact (S.agree n).floor _

theorem punct_φ (n : ι) (y : (Z n (S.p j)).S) : inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ (Bn' n).punct ↔ inc (Z n) (S.p j) y ∈ (Bn n).punct := by
  rw [← S.f_inc]; exact (S.agree n).punct _

theorem free_φ (n : ι) (y : (Z n (S.p j)).S) :
    inc (Z' n) (S.p' j) ((S.φ n j).φ y) ∈ (Bn' n).free ↔ inc (Z n) (S.p j) y ∈ (Bn n).free := by
  rw [← S.f_inc]; exact or_congr (or_congr ((S.agree n).neg _) ((S.agree n).mark _)) ((S.agree n).pos _)

/-- The shifts of the floors. -/
def shift (n : ι) : ℕ → ℝ := (S.agree n).comm_a.choose

theorem a_φ (n : ι) (y : (Z n (S.p j)).S) (h : inc (Z n) (S.p j) y ∉ (Bn n).punct) (h' : inc (Z n) (S.p j) y ∉ S.hid n) :
    (Bn' n).a (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).a (inc (Z n) (S.p j) y) + S.shift n ((Bn n).floor (inc (Z n) (S.p j) y)) := by
  rw [← S.f_inc]; exact (S.agree n).comm_a.choose_spec _ h h'

theorem rd_φ (n : ι) (g : Q → ℝ) (y : (Z n (S.p j)).S) (h' : inc (Z n) (S.p j) y ∉ S.hid n) : (Bn' n).rd g (inc (Z' n) (S.p' j) ((S.φ n j).φ y)) = (Bn n).rd g (inc (Z n) (S.p j) y) := by
  have h1 := (S.agree n).orbit (inc (Z n) (S.p j) y)
  rw [S.f_inc] at h1
  by_cases h : inc (Z n) (S.p j) y ∈ (Bn n).punct
  · obtain ⟨P, hP⟩ := (S.isShape n).exists_orbit h
    rw [hP] at h1
    simp only [rd, h1, hP]
  · rw [rd_of_notMem (S.isShape n) h, rd_of_notMem (S.isShape' n) fun h' => h ((S.punct_φ n y).1 h'), ← S.f_inc]
    exact congrArg g ((S.agree n).comm_u _ h h')

theorem isoRead_eq (q : (X (S.p j)).S) (n : ι) (z : ℂ) :
    isoRead (S.Ψ j) (fun n => S.ψ n j) q n z = (S.φ n j).φ (((Φ (S.p j)).coords q n).symm z) := rfl

include S in
theorem exists_loops : ∃ Γ : Set (EmbeddedLoop E Q), Γ.Finite ∧ (∀ γ ∈ Γ, IsReebLoop H γ) ∧ B.HasLoops Γ ∧ B'.HasLoops Γ := by
  obtain ⟨Γ, h1, h2, h3⟩ := S.isBuilding.exists_loops
  obtain ⟨Γ', h1', h2', h3'⟩ := S.isBuilding'.exists_loops
  refine ⟨Γ ∪ Γ', h1.union h1', fun γ h => h.elim (h2 γ) (h2' γ), fun z hz P hP => ?_, fun z hz P hP => ?_⟩
  · obtain ⟨γ, a, b⟩ := h3 z hz P hP; exact ⟨γ, Or.inl a, b⟩
  · obtain ⟨γ, a, b⟩ := h3' z hz P hP; exact ⟨γ, Or.inr a, b⟩

include S in
theorem finite_free : B.free.Finite := S.isBuilding.finite_special.subset subset_union_left

include S in
theorem finite_free' : B'.free.Finite := S.isBuilding'.finite_special.subset subset_union_left

/-- The levels `a'_n` at points near `x`, relative to `s_n + c_n`. -/
theorem tendsto_a {t : ∀ n, (Z n (S.p j)).S} {x : (X (S.p j)).S} (hx : inc X (S.p j) x ∉ B.punct) (ht : Near (Φ (S.p j)) t x) :
    Tendsto (fun n => (Bn' n).a (inc (Z' n) (S.p' j) ((S.φ n j).φ (t n))) - (L.s (B.floor (inc X (S.p j) x)) n + S.shift n (L.g (B.floor (inc X (S.p j) x))))) 𝒰 (𝓝 (B.a (inc X (S.p j) x))) := by
  refine (L.a_near _ t x hx ht).congr' ?_
  filter_upwards [L.floor_near _ t x ht, L.near_notMem_punct hx ht, S.seen _ t x hx ht] with n k1 k2 k3
  rw [S.a_φ n _ k2 k3, k1]; ring

/-- The functions `f ∘ u'_n` at points near `x`. -/
theorem tendsto_rd' {Γ : Set (EmbeddedLoop E Q)} (g : LoopFun Γ) (hΓ : B.HasLoops Γ) {t : ∀ n, (Z n (S.p j)).S} {x : (X (S.p j)).S} (hx : inc X (S.p j) x ∉ B.punct) (ht : Near (Φ (S.p j)) t x) :
    Tendsto (fun n => (Bn' n).rd g.1 (inc (Z' n) (S.p' j) ((S.φ n j).φ (t n)))) 𝒰 (𝓝 (B.rd g.1 (inc X (S.p j) x))) :=
  (L.tendsto_rd g S.isBuilding.isShape S.isShape hΓ ht).congr' ((S.seen _ t x hx ht).mono fun n k => (S.rd_φ n g.1 _ k).symm)

/-! ### Convergence or escape -/

variable [T2Space Q] [CompactSpace Q]
include S

/-- **Near a point `q` which is neither a node nor a puncture, `φ_n` converges or escapes into a neck.** -/
theorem alternative {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) :
    (S.Ψ' j).Alternative (isoRead (S.Ψ j) (fun n => S.ψ n j) q) 0 := by
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hM := L'.mapsTend (S.mem_μ' j) (S.μ'_notMem j) hB' S.three_le S.pos S.isShape' hΓ' (l := L'.s) (d := fun _ => 0) fun i _ => by
    simp only [sub_self]; exact tendsto_const_nhds
  have hst := hB'.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ' j) (h := S.μ'_notMem j) fun _ => 0
  have hV : {y : (X (S.p j)).S | inc X (S.p j) y ∉ B.punct ∧ B.floor (inc X (S.p j) y) = B.floor (inc X (S.p j) q)} ∈ 𝓝 q :=
    (continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt.eventually (hB.eventually_nhds hqp)
  obtain ⟨w, hw⟩ := exists_sharp_lim (𝒰 := 𝒰) Bn' B'.top Γ L'.g (L.g (B.floor (inc X (S.p j) q))) L'.s
    fun n => L.s (B.floor (inc X (S.p j) q)) n + S.shift n (L.g (B.floor (inc X (S.p j) q)))
  refine alternative_near (Φ := S.Ψ j) (Φ' := S.Ψ' j) (U' := fun n y => (Bn' n).sharp B'.top Γ L'.g (fun j => L'.s j n) (inc (Z' n) (S.p' j) y)) (fun n => S.ψ n j) hM.cont hM.lim hst hq hV (v := fun y => (w (B.a (inc X (S.p j) y)), fun g => B.rd g.1 (inc X (S.p j) y))) ?_
  rintro y ⟨h1, h2⟩ t ht
  have h3 := L.floor_near _ t y (Or.inl ht)
  have h4 := L.near_notMem_punct h1 (Or.inl ht)
  rw [h2] at h3
  refine hw (fun n => inc (Z' n) (S.p' j) ((S.φ n j).φ (t n))) _ _ (h3.mono fun n k => (S.floor_φ n _).trans k) (h4.mono fun n k k' => k ((S.punct_φ n _).1 k')) ?_ fun g => S.tendsto_rd' g hΓ h1 (Or.inl ht)
  have h5 := S.tendsto_a h1 (Or.inl ht)
  rwa [h2] at h5

omit [CompactSpace Q] in
/-- **Connected families with bounded levels do not enter the ends**: `T_n` are maps on discs, `T_n(0)` is near a point `q` which is no puncture, and the levels `a'_n` along `T_n` converge to a continuous function. Then `T_n(ζ_n)` is near a point which is no puncture. -/
theorem visible {T : ∀ n, ℂ → (Z n (S.p j)).S} (hT : ∀ K : ℝ, ∀ᶠ n in 𝒰, ContinuousOn (T n) (closedBall 0 K)) {q : (X (S.p j)).S} (hqp : inc X (S.p j) q ∉ B.punct)
    (h0 : Near (Φ (S.p j)) (fun n => T n 0) q) (hp : ∀ ζ z, Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰, inc (Z n) (S.p j) (T n (ζ n)) ∉ (Bn n).punct)
    (hfl : ∀ ζ z, Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) (S.p j) (T n (ζ n))) = L.g (B.floor (inc X (S.p j) q))) {α : ℂ → ℝ} (hα : Continuous α)
    (ha : ∀ ζ z, Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => (Bn' n).a (inc (Z' n) (S.p' j) ((S.φ n j).φ (T n (ζ n)))) -
      (L.s (B.floor (inc X (S.p j) q)) n + S.shift n (L.g (B.floor (inc X (S.p j) q))))) 𝒰 (𝓝 (α z))) {ζ : ι → ℂ} {z : ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) :
    ∃ x, inc X (S.p j) x ∉ B.punct ∧ Near (Φ (S.p j)) (fun n => T n (ζ n)) x := by
  have hB := S.isBuilding
  set e := B.floor (inc X (S.p j) q) with he
  have hnear : ∀ t : ∀ n, (Z n (S.p j)).S, ∃ x, Near (Φ (S.p j)) t x := fun t => by
    rcases (Φ (S.p j)).lim_or_esc' t with ⟨x, h⟩ | ⟨x, h⟩
    · exact ⟨x, Or.inl h⟩
    · exact ⟨x.1, Or.inr ⟨x.2, h⟩⟩
  set K := ‖z‖ + 1 with hK
  have hK0 : (0 : ℂ) ∈ closedBall (0 : ℂ) K := mem_closedBall_self (by positivity)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) K).exists_bound_of_continuousOn hα.continuousOn
  have hC' : ∀ z' ∈ closedBall (0 : ℂ) K, -C ≤ α z' ∧ α z' ≤ C := fun z' h => abs_le.1 (hC z' h)
  set lo := Real.sigmoid (-C - 1) with hlo
  set hi := Real.sigmoid (C + 1) with hhi
  have lo0 : 0 < lo := Real.sigmoid_pos _
  have hi1 : hi < 1 := Real.sigmoid_lt_one _
  have hmono : StrictMono Real.sigmoid := Real.sigmoid_strictMono
  set ψ : ι → ℂ → ℝ := fun n w => (Bn n).lev (L.g e) (L.s e n) (inc (Z n) (S.p j) (T n w)) with hψ
  -- the values of the level function along `T_n`
  have hval : ∀ (ξ : ι → ℂ), (∀ᶠ n in 𝒰, ξ n ∈ closedBall (0 : ℂ) K) → ∀ x, Near (Φ (S.p j)) (fun n => T n (ξ n)) x →
      (inc X (S.p j) x ∈ B.punct → Tendsto (fun n => ψ n (ξ n)) 𝒰 (𝓝 0) ∨ Tendsto (fun n => ψ n (ξ n)) 𝒰 (𝓝 1)) ∧
      (inc X (S.p j) x ∉ B.punct → ∀ᶠ n in 𝒰, ψ n (ξ n) ∈ Ioo lo hi) := fun ξ hξ x hx => by
    obtain ⟨w, hw, hw'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) K) hξ
    refine ⟨fun hxp => ?_, fun hxp => ?_⟩
    · have h1 : Tendsto (fun n => ψ n (ξ n)) 𝒰 (𝓝 (B.lev e 0 (inc X (S.p j) x))) :=
        L.tendsto_lev hB.isShape S.isShape (hB.floor_le _) (by simp only [sub_self]; exact tendsto_const_nhds) hx
      rcases lt_trichotomy (B.floor (inc X (S.p j) x)) e with h2 | h2 | h2
      · rw [lev_of_lt h2] at h1; exact Or.inl h1
      · rcases hxp with h3 | h3
        · rw [lev_of_pos h2 h3] at h1; exact Or.inr h1
        · rw [lev_of_neg hB.isShape h2 h3] at h1; exact Or.inl h1
      · rw [lev_of_gt h2] at h1; exact Or.inr h1
    · have h1 : Tendsto (fun n => (Bn n).a (inc (Z n) (S.p j) (T n (ξ n))) - L.s e n) 𝒰 (𝓝 (α w)) := by
        refine (ha ξ w hw').congr' ?_
        filter_upwards [hp ξ w hw', hfl ξ w hw', S.seen _ _ x hxp hx] with n k1 k2 k3
        rw [S.a_φ n _ k1 k3, k2]; ring
      have h2 := hC' w hw
      filter_upwards [hp ξ w hw', hfl ξ w hw', h1.eventually (isOpen_Ioo.mem_nhds (show α w ∈ Ioo (-C - 1) (C + 1) from ⟨by linarith, by linarith⟩))] with n k1 k2 k3
      rw [hψ]
      simp only
      rw [lev_of_eq k2 k1]
      exact ⟨hmono k3.1, hmono k3.2⟩
  -- two gaps
  have hgap : ∀ᶠ n in 𝒰, ∀ w ∈ closedBall (0 : ℂ) K, ψ n w ≠ lo / 2 ∧ ψ n w ≠ (1 + hi) / 2 := by
    refine eventually_forall_of_seq fun ξ hξ => ?_
    obtain ⟨x, hx⟩ := hnear fun n => T n (ξ n)
    by_cases hxp : inc X (S.p j) x ∈ B.punct
    · rcases (hval ξ hξ x hx).1 hxp with h | h
      · filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < lo / 2 by positivity))] with n k
        exact ⟨k.ne, ne_of_lt (by have := hmono (show -C - 1 < C + 1 by have := (norm_nonneg _).trans (hC 0 hK0); linarith); linarith)⟩
      · filter_upwards [h.eventually (lt_mem_nhds (show (1 + hi) / 2 < 1 by linarith))] with n k
        exact ⟨ne_of_gt (by have := hmono (show -C - 1 < C + 1 by have := (norm_nonneg _).trans (hC 0 hK0); linarith); linarith), k.ne'⟩
    · filter_upwards [(hval ξ hξ x hx).2 hxp] with n k
      exact ⟨ne_of_gt (by linarith [k.1]), ne_of_lt (by linarith [k.2])⟩
  have h00 := (hval (fun _ => 0) (Eventually.of_forall fun _ => hK0) q h0).2 hqp
  have hcon : ∀ᶠ n in 𝒰, ∀ w ∈ closedBall (0 : ℂ) K, lo / 2 < ψ n w ∧ ψ n w < (1 + hi) / 2 := by
    filter_upwards [hgap, h00, hT K] with n k1 k2 k3 w hw
    have hc : ContinuousOn (ψ n) (closedBall 0 K) :=
      ((S.isBuildingN n).continuous_lev S.three_le S.pos _ _).comp_continuousOn ((continuous_sigmaMk (σ := fun c => (Z n c).S) (i := S.p j)).comp_continuousOn k3)
    have hpc : IsPreconnected (closedBall (0 : ℂ) K) := (convex_closedBall _ _).isPreconnected
    constructor
    · by_contra hcon
      obtain ⟨w', hw', h⟩ := hpc.intermediate_value hw hK0 hc ⟨not_lt.1 hcon, by linarith [k2.1]⟩
      exact (k1 w' hw').1 h
    · by_contra hcon
      obtain ⟨w', hw', h⟩ := hpc.intermediate_value hK0 hw hc ⟨by linarith [k2.2], not_lt.1 hcon⟩
      exact (k1 w' hw').2 h
  have hζK : ∀ᶠ n in 𝒰, ζ n ∈ closedBall (0 : ℂ) K := by
    filter_upwards [hζ.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with n hn using mem_closedBall_zero_iff.2 hn.le
  obtain ⟨x, hx⟩ := hnear fun n => T n (ζ n)
  refine ⟨x, fun hxp => ?_, hx⟩
  rcases (hval ζ hζK x hx).1 hxp with h | h
  · obtain ⟨n, k1, k2, k3⟩ := ((h.eventually (gt_mem_nhds (show (0 : ℝ) < lo / 2 by positivity))).and (hcon.and hζK)).exists
    exact absurd (k2 _ k3).1 (not_lt.2 k1.le)
  · obtain ⟨n, k1, k2, k3⟩ := ((h.eventually (lt_mem_nhds (show (1 + hi) / 2 < 1 by linarith))).and (hcon.and hζK)).exists
    exact absurd (k2 _ k3).2 (not_lt.2 k1.le)

/-- **If `φ_n` maps a neighbourhood of `q` to one point `x'` of `B'`, the component of `q` is a trivial cylinder**, and the levels at `x'` are not bounded, that is, `x'` is a puncture. -/
theorem isTrivialCyl_of_near {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) {x' : (X' (S.p' j)).S}
    {W : ∀ n, OpenPartialHomeomorph (Z' n (S.p' j)).S ℂ} {θ : ℝ} (hW : EndCoord Φ' Bn' (S.p' j) x' W θ)
    (h : ∀ᶠ p in 𝓝 q, ∀ t, (Φ (S.p j)).Lim t p → Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) x' ∧ ∀ᶠ n in 𝒰, W n ((S.φ n j).φ (t n)) ≠ 0) :
    B.IsTrivialCyl (inc X (S.p j) q) ∧ θ ≠ 0 := by
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  -- a disc on which the hypothesis holds
  obtain ⟨ρ, hρ, hρ1, hρp⟩ : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ∀ z ∈ closedBall (0 : ℂ) ρ, ∀ t, (Φ (S.p j)).Lim t (((Φ (S.p j)).coord q).symm z) →
      Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) x' ∧ ∀ᶠ n in 𝒰, W n ((S.φ n j).φ (t n)) ≠ 0 := by
    have h2 := (((Φ (S.p j)).coord q).continuousAt_symm (m4 (mem_ball_self one_pos))).eventually (hs0.symm ▸ h)
    obtain ⟨r', hr', h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    exact ⟨min (r' / 2) (1 / 2), by positivity, min_le_right _ _, fun z hz => h3 z (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hz)⟩
  -- the points `φ_n(ζ_n)`
  have key : ∀ (ζ : ι → ℂ) (z : ℂ), z ∈ closedBall (0 : ℂ) ρ → Tendsto ζ 𝒰 (𝓝 z) →
      (Φ (S.p j)).Lim (fun n => ((Φ (S.p j)).coords q n).symm (ζ n)) (((Φ (S.p j)).coord q).symm z) ∧
      Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n))) x' ∧
      ∀ᶠ n in 𝒰, W n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n))) ≠ 0 := fun ζ z hz hζ => by
    have a1 := (Φ (S.p j)).lim_coords q hq z (closedBall_subset_ball (hρ1.trans_lt (by norm_num)) hz) ζ hζ
    exact ⟨a1, hρp z hz _ a1⟩
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  obtain ⟨b1, b2, b3⟩ := key (fun _ => 0) 0 h00 tendsto_const_nhds
  rw [hs0] at b1
  set a : ι → ℂ := fun n => W n ((S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) with ha
  -- points with comparable coordinates
  have hexp := fun (ζ : ι → ℂ) (z : ℂ) (hζ : Tendsto ζ 𝒰 (𝓝 z)) => hW.exp _ b2 b3 ζ z hζ
  have hexp' : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰,
      (W n).symm (a n * Complex.exp (ζ n)) ∉ General.nodalPts (Z' n (S.p' j)) ∧ inc (Z' n) (S.p' j) ((W n).symm (a n * Complex.exp (ζ n))) ∉ (Bn' n).free := fun ζ z hζ => by
    obtain ⟨c1, c2⟩ := hexp ζ z hζ
    refine hW.special _ c2 ?_
    filter_upwards [c1, b3] with n k1 k2
    rw [(W n).right_inv k1]
    exact mul_ne_zero k2 (Complex.exp_ne_zero _)
  -- the maps `T_n = φ_n⁻¹` in the coordinate `ζ`
  set T : ∀ n, ℂ → (Z n (S.p j)).S := fun n w => (S.φ n j).symm.φ ((W n).symm (a n * Complex.exp w)) with hT
  have hφT : ∀ n w, (S.φ n j).φ (T n w) = (W n).symm (a n * Complex.exp w) := fun n w => S.φ_symm n _
  have hT0 : ∀ᶠ n in 𝒰, ((Φ (S.p j)).coords q n).symm 0 = T n 0 := by
    filter_upwards [(hW.near _ b2).1] with n k1
    refine (S.φ n j).φ.injective ((hφT n 0).trans ?_).symm
    rw [Complex.exp_zero, mul_one]
    exact (W n).left_inv k1
  have hTc : ∀ K : ℝ, ∀ᶠ n in 𝒰, ContinuousOn (T n) (closedBall 0 K) := fun K => by
    have h1 : ∀ᶠ n in 𝒰, ∀ w ∈ closedBall (0 : ℂ) K, a n * Complex.exp w ∈ (W n).target := by
      refine eventually_forall_of_seq fun ζ hζ => ?_
      obtain ⟨z, hz, hζ'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) K) hζ
      exact (hexp ζ z hζ').1
    filter_upwards [h1] with n k1
    exact (S.φ n j).symm.φ.continuous.comp_continuousOn ((W n).continuousOn_symm.comp (by fun_prop) k1)
  have hTnear : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (T n (ζ n))) x' := fun ζ z hζ => by
    simp only [hφT]; exact (hexp ζ z hζ).2
  have hTp : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰, inc (Z n) (S.p j) (T n (ζ n)) ∉ (Bn n).punct := fun ζ z hζ => by
    filter_upwards [hexp' ζ z hζ] with n k k'
    rw [← S.punct_φ, hφT] at k'
    rcases BuildingData.punct_subset k' with k' | k'
    · exact k.2 k'
    · exact k.1 (nodal_piece.1 k')
  have hTf : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) (S.p j) (T n (ζ n))) = L.g (B.floor (inc X (S.p j) q)) := fun ζ z hζ => by
    filter_upwards [L'.floor_near _ _ x' (hTnear ζ z hζ), L'.floor_near _ _ x' b2, L.floor_near _ _ q (Or.inl b1)] with n k1 k2 k3
    rw [S.floor_φ] at k1 k2
    exact k1.trans (k2.symm.trans k3)
  have hTa : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => (Bn' n).a (inc (Z' n) (S.p' j) ((S.φ n j).φ (T n (ζ n)))) -
      (L.s (B.floor (inc X (S.p j) q)) n + S.shift n (L.g (B.floor (inc X (S.p j) q))))) 𝒰 (𝓝 (B.a (inc X (S.p j) q) + θ * z.re)) := fun ζ z hζ => by
    refine ((S.tendsto_a hqp (Or.inl b1)).add (hW.a _ b2 b3 ζ z hζ)).congr fun n => ?_
    rw [hφT]; ring
  have hvis : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∃ x, inc X (S.p j) x ∉ B.punct ∧ Near (Φ (S.p j)) (fun n => T n (ζ n)) x := fun ζ z hζ =>
    S.visible (α := fun z => B.a (inc X (S.p j) q) + θ * z.re) hTc hqp (Or.inl ((Φ (S.p j)).lim_congr b1 hT0)) hTp hTf (by fun_prop) hTa hζ
  -- the limit of `U_n ∘ φ_n⁻¹`
  have hTa' : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => (Bn n).a (inc (Z n) (S.p j) (T n (ζ n))) - L.s (B.floor (inc X (S.p j) q)) n) 𝒰 (𝓝 (B.a (inc X (S.p j) q) + θ * z.re)) := fun ζ z hζ => by
    obtain ⟨x, hx, hx'⟩ := hvis ζ z hζ
    refine (hTa ζ z hζ).congr' ?_
    filter_upwards [hTp ζ z hζ, hTf ζ z hζ, S.seen _ _ x hx hx'] with n k1 k2 k3
    rw [S.a_φ n _ k1 k3, k2]; ring
  obtain ⟨w, hw⟩ := exists_sharp_lim (𝒰 := 𝒰) Bn B.top Γ L.g (L.g (B.floor (inc X (S.p j) q))) L.s (L.s (B.floor (inc X (S.p j) q)))
  have hM := L.mapsTend (S.mem_μ j) (S.μ_notMem j) hB S.three_le S.pos S.isShape hΓ (l := L.s) (d := fun _ => 0) fun i _ => by
    simp only [sub_self]; exact tendsto_const_nhds
  have hst := hB.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ j) (h := S.μ_notMem j) fun _ => 0
  have hrd : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → ∀ g : LoopFun Γ, Tendsto (fun n => (Bn n).rd g.1 (inc (Z n) (S.p j) (T n (ζ n)))) 𝒰 (𝓝 (B'.rd g.1 (inc X' (S.p' j) x'))) :=
    fun ζ z hζ g => by
      obtain ⟨x, hx, hx'⟩ := hvis ζ z hζ
      exact (L'.tendsto_rd g hB'.isShape S.isShape' hΓ' (hTnear ζ z hζ)).congr' ((S.seen _ _ x hx hx').mono fun n k => S.rd_φ n g.1 _ k)
  have hs1 : ∀ᶠ n in 𝒰, ∀ z ∈ closedBall (0 : ℂ) ρ, isoRead (S.Ψ j) (fun n => S.ψ n j) q n z ∈ (W n).source ∧ W n (isoRead (S.Ψ j) (fun n => S.ψ n j) q n z) ≠ 0 := by
    refine eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hζ'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) ρ) hζ
    obtain ⟨-, c2, c3⟩ := key ζ z hz hζ'
    filter_upwards [(hW.near _ c2).1, c3] with n k1 k2 using ⟨k1, k2⟩
  have hs2 : ∀ K : ℝ, ∀ᶠ n in 𝒰, ∀ ζ ∈ closedBall (0 : ℂ) K, a n * Complex.exp ζ ∈ (W n).target ∧ (W n).symm (a n * Complex.exp ζ) ∉
        (withMarks (Z' n (S.p' j)) (L'.marksOf (S.mem_μ' j) n) (L'.marksOf_notMem (S.mem_μ' j) n)).special := by
    refine fun K => eventually_forall_of_seq fun ζ hζ => ?_
    obtain ⟨z, hz, hζ'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) K) hζ
    filter_upwards [(hexp ζ z hζ').1, hexp' ζ z hζ'] with n k1 k2
    refine ⟨k1, ?_⟩
    rintro (k3 | k3)
    · exact k2.2 ((L'.mem_range_marksOf (S.mem_μ' j) n _).1 k3)
    · exact k2.1 k3
  have hs3 : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → Tendsto (fun n => (Bn n).sharp B.top Γ L.g (fun j => L.s j n) (inc (Z n) (S.p j) (T n (ζ n)))) 𝒰
      (𝓝 (w (B.a (inc X (S.p j) q) + θ * z.re), fun g => B'.rd g.1 (inc X' (S.p' j) x'))) := fun ζ z hζ =>
    hw _ _ _ (hTf ζ z hζ) (hTp ζ z hζ) (hTa' ζ z hζ) (hrd ζ z hζ)
  obtain ⟨F, hF0, hF1, hF2, hF3, hF4⟩ := exists_plane_of_escape (Φ := S.Ψ j) (fun n => S.ψ n j)
    (U := fun n y => (Bn n).sharp B.top Γ L.g (fun j => L.s j n) (inc (Z n) (S.p j) y)) hM.cont hM.lim hst hq
    (W := W) (hW.hol.mono fun _ h => p1soHolChart_withMarks h) hρ hρ1 hs1 (a := a) (fun n => rfl) hs2
    (v := fun z => (w (B.a (inc X (S.p j) q) + θ * z.re), fun g => B'.rd g.1 (inc X' (S.p' j) x'))) hs3
  have hF2' : ∀ z, (Φ (S.p j)).Lim (fun n => T n z) (F z) := fun z => hF2 _ z tendsto_const_nhds
  -- the conclusion
  have h1 : ∀ (g : LoopFun Γ) z, B.rd g.1 (inc X (S.p j) (F z)) = B'.rd g.1 (inc X' (S.p' j) x') := fun g z =>
    tendsto_nhds_unique (L.tendsto_rd g hB.isShape S.isShape hΓ (Or.inl (hF2' z))) (hrd _ z tendsto_const_nhds g)
  obtain ⟨h2, h3⟩ := isUnstable_of_plane hF1 hF3 hF4
  rw [hF0] at h2 h3
  have htriv : B.IsTrivialCyl (inc X (S.p j) q) := by
    refine hB.isTrivialCyl_of_rd S.three_le S.pos hf hR ((isUnstable_withMarks B (S.mem_μ j) q).1 h2) fun g y hy => ?_
    rw [connectedComponent_inc] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    refine h3 (fun y => B.rd g.1 (inc X (S.p j) y)) ((hB.continuous_rd S.three_le S.pos hΓ g).comp (continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)))
      (fun z => ?_) y hy
    have := h1 g 0
    rw [hF0] at this
    exact (h1 g z).trans this.symm
  refine ⟨htriv, fun hθ => ?_⟩
  -- for `θ = 0` the function `a` is constant on the component
  obtain ⟨y, hy, hne⟩ := htriv.exists_lev_ne hB.isShape rfl 0
  rw [connectedComponent_inc] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  have h4 : ∀ z, B.lev (B.floor (inc X (S.p j) q)) 0 (inc X (S.p j) (F z)) = Real.sigmoid (B.a (inc X (S.p j) q)) := fun z => by
    refine tendsto_nhds_unique (L.tendsto_lev (l := L.s (B.floor (inc X (S.p j) q))) hB.isShape S.isShape (hB.floor_le _) (by simp only [sub_self]; exact tendsto_const_nhds) (Or.inl (hF2' z))) ?_
    have h5 := hTa' (fun _ => z) z tendsto_const_nhds
    rw [hθ, zero_mul, add_zero] at h5
    refine (analyticAt_sigmoid.continuousAt.tendsto.comp h5).congr' ?_
    filter_upwards [hTp (fun _ => z) z tendsto_const_nhds, hTf (fun _ => z) z tendsto_const_nhds] with n k1 k2
    exact (lev_of_eq k2 k1).symm
  refine hne (h3 (fun y => B.lev (B.floor (inc X (S.p j) q)) 0 (inc X (S.p j) y)) ((hB.continuous_lev S.three_le S.pos _ _).comp (continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)))
    (fun z => ?_) y hy)
  have := h4 0
  rw [hF0] at this
  exact (h4 z).trans this.symm

end VisSeq

end SFT
