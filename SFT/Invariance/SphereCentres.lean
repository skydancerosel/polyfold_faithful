import SFT.Invariance.MarkedOpen
import SFT.Invariance.MarkedSphere
import SFT.Building.CylRotation
import GWMemoir.P1Hc3

/-!
# The two centres of a sphere with three marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the constant spheres with three marked points; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1.

A sphere with three marked points is `S² = ℂ ∪ {∞}` with the marked points `1, ω, ω²`, `ω³ = 1`. The holomorphic automorphisms which permute the marked points are the six maps `z ↦ ω^i z^{±1}`; they preserve the set `{0, ∞}`. So the two points `0, ∞` are defined by the marked points up to their order.

* `rootPts`: the points `1, ω, ω²` of `S²`.
* **`HolAutS2.image_poles`**: a holomorphic automorphism of `S²` which preserves `rootPts` preserves `{0, ∞}`.
* `NodedSurface.centres M`: the images of `0, ∞` under the parametrizations of a component by `S²` which map `rootPts` onto `M`; `centres_eq`: one parametrization suffices; `centres_iso`: they are carried along by isomorphisms.
* **`Building.sphereCentres`**: the two centres of the marked sphere of a building; `sphereCentres_iso`, `sphereCentres_not_special`, `mem_sphereSet_of_centre`.
* `Building.IsMarked.connSet_eq`: in a building with a marked sphere the connected part of every marked point of the sphere is its component.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. The automorphisms which permute the third roots of unity -/

/-- The points `1, ω, ω²` of `S²`, where `ω` is a primitive third root of unity. -/
def rootPts : Set S2 := {y | ∃ w : ℂ, w ^ 3 = 1 ∧ y = zetaS.symm w}

/-- The primitive third root of unity `e^{2πi/3}`. -/
def omg : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

theorem isPrimitiveRoot_omg : IsPrimitiveRoot omg 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem omg_ne_zero : omg ≠ 0 := Complex.exp_ne_zero _

/-- The points `ω^i`. -/
def rootPt (i : Fin 3) : S2 := zetaS.symm (omg ^ (i : ℕ))

theorem zetaS_symm_injective : Injective zetaS.symm := fun a b h => by rw [← zetaS_symm_apply a, h, zetaS_symm_apply]

theorem rootPt_injective : Injective rootPt := fun i j h => Fin.ext (isPrimitiveRoot_omg.pow_inj i.2 j.2 (zetaS_symm_injective h))

theorem range_rootPt : range rootPt = rootPts := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, by rw [← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_omg.pow_eq_one, one_pow], rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, rfl⟩ := isPrimitiveRoot_omg.eq_pow_of_pow_eq_one hw
    exact ⟨⟨i, hi⟩, rfl⟩

theorem ncard_rootPts : rootPts.ncard = 3 := by
  rw [← range_rootPt, ncard_range_of_injective rootPt_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem zeroS_notMem_rootPts : zeroS ∉ rootPts := by
  rintro ⟨w, hw, h⟩
  have h1 := congrArg zetaS h
  rw [zetaS_zeroS, zetaS_symm_apply] at h1
  rw [← h1] at hw; norm_num at hw

theorem inftyS_notMem_rootPts : inftyS ∉ rootPts := by
  rintro ⟨w, -, h⟩
  exact mem_zetaS_source.1 (zetaS.map_target (mem_univ w)) h.symm

/-- The multiplication by `l ≠ 0` as a holomorphic automorphism. -/
def mulAut (l : ℂ) (hl : l ≠ 0) : HolAutS2 where
  φ := mulS l
  ψ := mulS l⁻¹
  smooth_φ := contMDiff_mulS hl
  smooth_ψ := contMDiff_mulS (inv_ne_zero hl)
  left := mulS_mulS (inv_mul_cancel₀ hl)
  right := mulS_mulS (mul_inv_cancel₀ hl)
  holo y v := (holo_mulS hl y v).symm

theorem eq_pole_of_mulS_eq {l : ℂ} (h1 : l ≠ 1) {y : S2} (h : mulS l y = y) : y = zeroS ∨ y = inftyS := by
  by_cases hy : y = inftyS
  · exact Or.inr hy
  · have h2 := congrArg zetaS h
    rw [zetaS_mulS l hy] at h2
    have h3 : zetaS y = 0 := by
      have h4 : (l - 1) * zetaS y = 0 := by rw [sub_mul, h2]; ring
      exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h1)
    left
    rw [← zetaS.left_inv (mem_zetaS_source.2 hy), h3]; rfl

private theorem perm_three (σ : Fin 3 → Fin 3) (h : Injective σ) : (∀ i, σ (i + 1) = σ i + 1) ∨ ∀ i, σ (i + 1) = σ i + 2 := by
  revert σ; decide

private theorem mulS_rootPt (i : Fin 3) (k : ℕ) (j : Fin 3) (h : ((i : ℕ) + k) % 3 = j) : mulS (omg ^ k) (rootPt i) = rootPt j := by
  rw [rootPt, mulS_symm, rootPt, ← h, ← pow_add, add_comm k, ← pow_mod_orderOf, ← isPrimitiveRoot_omg.eq_orderOf]

/-- **A holomorphic automorphism of `S²` which preserves `{1, ω, ω²}` preserves `{0, ∞}`.** -/
theorem image_poles (Φ : HolAutS2) (h : Φ.φ '' rootPts = rootPts) : ({Φ.φ zeroS, Φ.φ inftyS} : Set S2) = {zeroS, inftyS} := by
  have hi := p1hc_aut_inj Φ
  have h1 : ∀ i, ∃ j, rootPt j = Φ.φ (rootPt i) := fun i => by
    have h2 : Φ.φ (rootPt i) ∈ rootPts := h ▸ mem_image_of_mem _ (range_rootPt ▸ mem_range_self i)
    rw [← range_rootPt] at h2; exact h2
  choose σ hσ using h1
  have hσi : Injective σ := fun i j hij => rootPt_injective (hi (by rw [← hσ, ← hσ, hij]))
  obtain ⟨c, hc⟩ := p1so_conf rootPt_injective
  have key : ∀ k : ℕ, (k = 1 ∨ k = 2) → (∀ i, σ (i + 1) = σ i + Fin.ofNat 3 k) → ({Φ.φ zeroS, Φ.φ inftyS} : Set S2) = {zeroS, inftyS} := fun k hk hs => by
    have h0 : omg ^ k ≠ 0 := pow_ne_zero _ omg_ne_zero
    have h1 : omg ^ k ≠ 1 := isPrimitiveRoot_omg.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h3 : (p1MAutComp (mulAut omg omg_ne_zero) Φ).φ = (p1MAutComp Φ (mulAut (omg ^ k) h0)).φ := by
      refine p1iny_holAut_eq _ _ c fun i => ?_
      rw [hc]
      change Φ.φ (mulS omg (rootPt i)) = mulS (omg ^ k) (Φ.φ (rootPt i))
      have e1 : mulS omg (rootPt i) = rootPt (i + 1) := by
        have := mulS_rootPt i 1 (i + 1) (by rw [Fin.val_add]; rfl)
        rwa [pow_one] at this
      rw [e1, ← hσ, ← hσ, hs]
      refine (mulS_rootPt (σ i) k _ ?_).symm
      rcases hk with rfl | rfl <;> rw [Fin.val_add] <;> rfl
    have h4 : ∀ y, mulS omg y = y → Φ.φ y = zeroS ∨ Φ.φ y = inftyS := fun y hy => eq_pole_of_mulS_eq h1 (by
      have h5 : Φ.φ (mulS omg y) = mulS (omg ^ k) (Φ.φ y) := congrFun h3 y
      rw [← h5, hy])
    have hne : Φ.φ zeroS ≠ Φ.φ inftyS := hi.ne zeroS_ne_inftyS
    rcases h4 _ (mulS_zero omg) with a | a <;> rcases h4 _ (mulS_infty omg) with b | b
    · exact absurd (a.trans b.symm) hne
    · rw [a, b]
    · rw [a, b, pair_comm]
    · exact absurd (a.trans b.symm) hne
  rcases perm_three σ hσi with hs | hs
  · exact key 1 (Or.inl rfl) hs
  · exact key 2 (Or.inr rfl) hs

/-! ## 2. The centres of three points on a component -/

namespace NodedSurface

variable {X Y : NodedSurface} {M : Set X.S}

/-- **The centres of `M`**: the images of `0, ∞` under the parametrizations of a component by `S²` which map `1, ω, ω²` onto `M`. -/
def centres (X : NodedSurface) (M : Set X.S) : Set X.S := {x | ∃ (_ : Nonempty X.S) (z : X.S) (g : S2 → X.S), P1soPar X.conn z g ∧ g '' rootPts = M ∧ (x = g zeroS ∨ x = g inftyS)}

/-- One parametrization gives the centres. -/
theorem centres_eq [Nonempty X.S] {z : X.S} {g : S2 → X.S} (hg : P1soPar X.conn z g) (hM : g '' rootPts = M) : X.centres M = {g zeroS, g inftyS} := by
  refine Subset.antisymm ?_ fun x hx => ⟨‹_›, z, g, hg, hM, hx⟩
  rintro x ⟨_, z', g', hg', hM', hx⟩
  have h0 : rootPt 0 ∈ rootPts := range_rootPt ▸ mem_range_self 0
  have hr : range g = connectedComponent z := hg.range_eq
  have hr' : range g' = connectedComponent z' := hg'.range_eq
  have hK : connectedComponent z = connectedComponent z' := by
    obtain ⟨p, -, hp⟩ : g (rootPt 0) ∈ g' '' rootPts := hM' ▸ hM ▸ mem_image_of_mem g h0
    have a1 : g (rootPt 0) ∈ connectedComponent z := hr ▸ mem_range_self _
    have a2 : g (rootPt 0) ∈ connectedComponent z' := hp ▸ hr' ▸ mem_range_self _
    exact (connectedComponent_eq a1).trans (connectedComponent_eq a2).symm
  obtain ⟨Φ, hΦ⟩ := p1hc_par_unique hg' hg (p1soK_eq'.2 hK.symm)
  have h0' : g ∘ Φ.φ = g' := funext fun s => (hΦ s).symm
  have h1 : Φ.φ '' rootPts = rootPts := hg.inj.image_injective ((image_comp g Φ.φ rootPts).symm.trans ((congrArg (· '' rootPts) h0').trans (hM'.trans hM.symm)))
  have h2 := image_poles Φ h1
  have h3 : ({g' zeroS, g' inftyS} : Set X.S) = {g zeroS, g inftyS} := by
    have e : ∀ s, g' s = g (Φ.φ s) := hΦ
    rw [e, e, ← image_pair, h2, image_pair]
  exact h3 ▸ hx

/-- A parametrization of a component composed with an isomorphism. -/
theorem par_iso [Nonempty X.S] [Nonempty Y.S] {z : X.S} {g : S2 → X.S} (hg : P1soPar X.conn z g) (f : X.Iso Y) : P1soPar Y.conn (f.φ z) fun s => f.φ (g s) := by
  have hch : ∀ s v, p1soDg Y.conn (fun s => f.φ (g s)) s v = f.D (g s) (p1soDg X.conn g s v) := fun s v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (mfderiv_comp s (f.mdiff (g s)) ((hg.smooth s).mdifferentiableAt (by simp)))
  have hr : (range g : Set X.S) = connectedComponent z := hg.range_eq
  refine ⟨f.φ.contMDiff.comp hg.smooth, f.injective.comp hg.inj, ?_, fun s v w h => ?_, fun s v => ?_⟩
  · change range (f.φ ∘ g) = connectedComponent (f.φ z)
    refine (range_comp f.φ g).trans ((congrArg (f.φ '' ·) hr).trans ?_)
    conv_lhs => rw [← preimage_connectedComponent f z]
    exact image_preimage_eq _ f.surjective
  · rw [hch, hch] at h
    exact hg.dinj s (f.D_injective _ h)
  · rw [hch, hch, hg.holo]
    exact f.D_J _ _

/-- **The centres are carried along by isomorphisms.** -/
theorem centres_iso (f : X.Iso Y) (M : Set X.S) : f.φ '' X.centres M = Y.centres (f.φ '' M) := by
  have key : ∀ {X Y : NodedSurface} (f : X.Iso Y) (M : Set X.S), f.φ '' X.centres M ⊆ Y.centres (f.φ '' M) := fun {X Y} f M => by
    rintro _ ⟨x, ⟨hX, z, g, hg, hM, hx⟩, rfl⟩
    have hY : Nonempty Y.S := ⟨f.φ z⟩
    have h1 : P1soPar Y.conn (f.φ z) fun s => f.φ (g s) := par_iso hg f
    refine ⟨hY, f.φ z, _, h1, ?_, ?_⟩
    · rw [← hM, ← image_comp]; rfl
    · rcases hx with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  refine Subset.antisymm (key f M) fun y hy => ?_
  have h1 := key f.symm (f.φ '' M) (mem_image_of_mem _ hy)
  rw [show f.symm.φ '' (f.φ '' M) = M from f.φ.toEquiv.symm_image_image M] at h1
  exact ⟨_, h1, f.symm.symm_φ_apply y⟩

/-- **Existence**: three points on a simply connected component have two centres on this component. -/
theorem exists_centrePar [Nonempty X.S] {z : X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hM : M.ncard = 3) (hz : M ⊆ connectedComponent z) : ∃ g : S2 → X.S, P1soPar X.conn z g ∧ g '' rootPts = M := by
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := z) hs
  obtain ⟨m, hm, rfl⟩ := exists_enum_three hM
  obtain ⟨g₁, hg₁, h1⟩ := exists_spherePar_three hg₀ (b := m) hm fun i => hz (mem_range_self i)
  obtain ⟨Φ, hΦ⟩ := exists_holAut_three rootPt_injective spherePts_injective
  refine ⟨_, spherePar_comp_aut hg₁ Φ, ?_⟩
  rw [← range_rootPt]
  refine (range_comp (g₁ ∘ Φ.φ) rootPt).symm.trans ?_
  exact congrArg range (funext fun i => (congrArg g₁ (hΦ i)).trans (h1 i))

end NodedSurface

/-! ## 3. The marked sphere of a building -/

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {α β : Building H 3 (δ.δ 0).δ}

/-- **The marked sphere**: the points on the components with marked points which have the invariant `sphereInv`. -/
def sphereSet (α : Building H 3 (δ.δ 0).δ) : Set α.dom.S := {y | ∃ x ∈ α.data.sphereMark, y ∈ connectedComponent x}

/-- All marked points of the marked sphere lie on one component, a sphere, on which there are no other special points; its connected part is this component. -/
theorem IsMarked.component (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) :
    SimplyConnectedSpace (connectedComponent x) ∧ α.data.special ∩ connectedComponent x = α.data.sphereMark ∧ α.connSet (α.dom.pieceOf x) = connectedComponent x ∧ α.connInv (α.dom.pieceOf x) = sphereInv := by
  obtain ⟨y, hy, h1, h2, h3, h4⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h5 : x ∈ connectedComponent y := (h2.symm.subset hx).2
  have h6 : α.dom.pieceOf x = α.dom.pieceOf y := h3.symm.subset h5
  rw [← connectedComponent_eq h5, h6]
  exact ⟨h1, h2, h3, h4⟩

/-- **The connected part of a marked point of the sphere is its component.** -/
theorem IsMarked.connSet_eq (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) : α.connSet (α.dom.pieceOf x) = connectedComponent x := (h.component hx).2.2.1

theorem IsMarked.sphereSet_eq (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) : α.sphereSet = connectedComponent x := by
  ext y
  refine ⟨fun ⟨x', hx', hy⟩ => ?_, fun hy => ⟨x, hx, hy⟩⟩
  have h1 : x' ∈ connectedComponent x := ((h.component hx).2.1.symm.subset hx').2
  rwa [connectedComponent_eq h1]

theorem IsMarked.nonempty_mark (h : α.IsMarked) : α.data.sphereMark.Nonempty := nonempty_of_ncard_ne_zero (by rw [h.marks]; norm_num)

theorem IsMarked.isClopen_sphereSet (h : α.IsMarked) : IsClopen α.sphereSet := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  rw [h.sphereSet_eq hx, ← h.connSet_eq hx]
  exact α.isClopen_connSet _

theorem IsMarked.special_inter (h : α.IsMarked) : α.data.special ∩ α.sphereSet = α.data.sphereMark := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  rw [h.sphereSet_eq hx]; exact (h.component hx).2.1

theorem mark_subset_sphereSet : α.data.sphereMark ⊆ α.sphereSet := fun x hx => ⟨x, hx, mem_connectedComponent⟩

/-- A component which meets the marked sphere is the marked sphere. -/
theorem IsMarked.component_eq (h : α.IsMarked) {y : α.dom.S} (hy : y ∈ α.sphereSet) : connectedComponent y = α.sphereSet := by
  obtain ⟨x, hx, hxy⟩ := hy
  rw [h.sphereSet_eq hx, connectedComponent_eq hxy]

theorem IsMarked.notMem_punct (h : α.IsMarked) {y : α.dom.S} (hy : y ∈ α.sphereSet) : y ∉ α.data.punct := fun h1 =>
  notMem_punct_of_mark (h.special_inter.subset ⟨BuildingData.punct_subset_special h1, hy⟩).1 h1

theorem IsMarked.notMem_nodalPts (h : α.IsMarked) {y : α.dom.S} (hy : y ∈ α.sphereSet) : y ∉ α.dom.nodalPts := fun h1 =>
  disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inr (h.special_inter.subset ⟨Or.inr h1, hy⟩).1)) h1

theorem IsMarked.not_trivial (h : α.IsMarked) {y : α.dom.S} (hy : y ∈ α.sphereSet) : ¬ α.data.IsTrivialCyl y := fun ⟨_, z, hz, z', _, _, h1, _⟩ => by
  have h2 : z ∈ α.data.special ∩ connectedComponent y := h1.symm ▸ Or.inl rfl
  rw [h.component_eq hy] at h2
  exact h.notMem_punct h2.2 (Or.inl hz)

theorem IsMarked.floor_const (h : α.IsMarked) {y y' : α.dom.S} (hy : y ∈ α.sphereSet) (hy' : y' ∈ α.sphereSet) : α.data.floor y = α.data.floor y' :=
  α.isBuilding.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent (h.component_eq hy ▸ hy : y ∈ connectedComponent y) (h.component_eq hy ▸ hy' : y' ∈ connectedComponent y)

/-- An isomorphism maps the marked sphere onto the marked sphere. -/
theorem mem_sphereSet_iso (f : Iso α β) {y : α.dom.S} : f.φ.φ y ∈ β.sphereSet ↔ y ∈ α.sphereSet := by
  have h1 : ∀ x y : α.dom.S, f.φ.φ y ∈ connectedComponent (f.φ.φ x) ↔ y ∈ connectedComponent x := fun x y => by
    rw [← preimage_connectedComponent f.φ x]; rfl
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [← f.sphereMark] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨x, hx, (h1 x y).1 hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨f.φ.φ x, f.sphereMark ▸ mem_image_of_mem _ hx, (h1 x y).2 hy⟩

theorem IsMarked.exists_centrePar (h : α.IsMarked) : ∃ (_ : Nonempty α.dom.S) (x : α.dom.S) (g : S2 → α.dom.S), x ∈ α.data.sphereMark ∧ P1soPar α.dom.conn x g ∧ g '' rootPts = α.data.sphereMark ∧ range g = α.sphereSet := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have : Nonempty α.dom.S := ⟨x⟩
  obtain ⟨g, hg, h1⟩ := NodedSurface.exists_centrePar (h.component hx).1 h.marks fun y hy => ((h.component hx).2.1.symm.subset hy).2
  exact ⟨this, x, g, hx, hg, h1, (hg.range_eq).trans (h.sphereSet_eq hx).symm⟩

theorem IsMarked.finite_centres (h : α.IsMarked) : (α.dom.centres α.data.sphereMark).Finite := by
  obtain ⟨_, x, g, -, hg, h1, -⟩ := h.exists_centrePar
  rw [NodedSurface.centres_eq hg h1]; exact Set.toFinite _

/-- **The two centres of the marked sphere**: the points `0, ∞` if the marked points are the third roots of unity. -/
def sphereCentres (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) : Finset α.dom.S := h.finite_centres.toFinset

theorem coe_sphereCentres (h : α.IsMarked) : (α.sphereCentres h : Set α.dom.S) = α.dom.centres α.data.sphereMark := h.finite_centres.coe_toFinset

theorem card_sphereCentres (h : α.IsMarked) : (α.sphereCentres h).card = 2 := by
  obtain ⟨_, x, g, -, hg, h1, -⟩ := h.exists_centrePar
  rw [← ncard_coe_finset, coe_sphereCentres, NodedSurface.centres_eq hg h1]
  exact ncard_pair (hg.inj.ne zeroS_ne_inftyS)

theorem sphereCentres_nonempty (h : α.IsMarked) : (α.sphereCentres h).Nonempty := Finset.card_pos.1 (by rw [card_sphereCentres h]; norm_num)

/-- The centres lie on the marked sphere. -/
theorem mem_sphereSet_of_centre (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.sphereCentres h) : x ∈ α.sphereSet := by
  obtain ⟨_, x', g, -, hg, h1, h2⟩ := h.exists_centrePar
  have h3 : x ∈ (α.sphereCentres h : Set α.dom.S) := hx
  rw [coe_sphereCentres, NodedSurface.centres_eq hg h1] at h3
  rw [← h2]
  rcases h3 with rfl | rfl <;> exact mem_range_self _

/-- **The centres are not special points and not on trivial cylinders.** -/
theorem sphereCentres_not_special (h : α.IsMarked) : ∀ x ∈ α.sphereCentres h, x ∉ α.data.special ∧ ¬ α.data.IsTrivialCyl x := fun x hx => by
  have h0 := mem_sphereSet_of_centre h hx
  refine ⟨fun h4 => ?_, h.not_trivial h0⟩
  have h5 : x ∈ α.data.sphereMark := h.special_inter.subset ⟨h4, h0⟩
  obtain ⟨_, x', g, -, hg, h1, h2⟩ := h.exists_centrePar
  have h3 : x ∈ (α.sphereCentres h : Set α.dom.S) := hx
  rw [coe_sphereCentres, NodedSurface.centres_eq hg h1] at h3
  rw [← h1] at h5
  obtain ⟨s, hs, hsx⟩ := h5
  rcases h3 with rfl | rfl
  · exact zeroS_notMem_rootPts (hg.inj hsx ▸ hs)
  · exact inftyS_notMem_rootPts (hg.inj hsx ▸ hs)

/-- **The centres are invariant under isomorphisms.** -/
theorem sphereCentres_iso (h : α.IsMarked) (h' : β.IsMarked) (f : Iso α β) : f.φ.φ '' α.sphereCentres h = β.sphereCentres h' := by
  rw [coe_sphereCentres, coe_sphereCentres, NodedSurface.centres_iso, f.sphereMark]

end Building

end SFT
