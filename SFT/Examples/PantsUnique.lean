import SFT.Examples.PantsUniqueDescent
import SFT.Examples.MappingTorusCoefficient
import SFT.Examples.PolarDerivatives
import SFT.Invariance.MarkedSphere

/-!
# Uniqueness of the sphere with three ends, and its automorphisms

Let `B = (1 1; 3 4)`, and let `P₀`, `P₁`, `P₂` be the periodic orbits in the mapping torus of `B` through `(0, 0)`, `(1/3, 0)`, `(2/21, 1/7)`, of the periods `1, 1, 2`. The holomorphic buildings are those of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

* `NodedSurface.exists_sphereIso_label`: a sphere with three points in a given order is `S²` with any three given points.
* **`Building.IsThreePointSphere.eq_refl`**: an automorphism of a sphere with three special points which keeps three points is the identity; `Building.IsThreePointSphere.wt_eq_one`: so `#Aut α = 1` if the two lower orbits are different.
* **`EigenBasis.exists_form`**: every holomorphic sphere with these ends is, after an isomorphism of the domain and a shift of `a`, the curve of a `PantsLift`.
* **`nonempty_iso_pants`**: two holomorphic buildings of the class of genus `0` with the lower ends `P₀, P₁`, the upper end `P₂` and the area `1/21` are isomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Spheres with three points -/

/-- **A sphere without nodal points with three points `m i` is `S²` with three given points `p i`.** -/
theorem NodedSurface.exists_sphereIso_label {X : NodedSurface} {z : X.S} (hs : SimplyConnectedSpace (connectedComponent z)) (hC : connectedComponent z = univ) (hN : X.nodes = ∅) {m : Fin 3 → X.S} (hm : Injective m) {p : Fin 3 → S2} (hp : Injective p) :
    ∃ e : X.Iso (spheres Unit), ∀ i, e.φ (m i) = sp () (p i) := by
  have : Nonempty X.S := ⟨z⟩
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := z) hs
  obtain ⟨g₁, hg₁, h1⟩ := exists_spherePar_three hg₀ (b := m) hm fun i => (hC ▸ mem_univ (m i) : m i ∈ connectedComponent z)
  obtain ⟨Φ, hΦ⟩ := exists_holAut_three hp spherePts_injective
  obtain ⟨g, hg, hgp⟩ : ∃ g : S2 → X.conn.S, P1soPar X.conn z g ∧ ∀ i, g (p i) = m i := ⟨_, spherePar_comp_aut hg₁ Φ, fun i => (congrArg g₁ (hΦ i)).trans (h1 i)⟩
  let G : (spheres Unit).S → X.S := fun y => g y.2
  have hGs : ∀ p, G (sp () p) = g p := fun _ => rfl
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G := fun y => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    exact contMDiffAt_sp_iff.2 (hg.smooth p)
  have hD : ∀ p, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G (sp () p) : E2 →L[ℝ] E2) = p1soDg X.conn g p := fun p => mfderiv_sp hGs p
  have hb : Bijective G := by
    constructor
    · intro y y' h
      obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      obtain ⟨⟨⟩, p', rfl⟩ := sp_surj y'
      exact congrArg (sp ()) (hg.inj h)
    · intro y
      have hy : y ∈ range g := by
        rw [hg.range_eq]; exact (hC ▸ mem_univ y : y ∈ connectedComponent z)
      obtain ⟨p, rfl⟩ := hy
      exact ⟨sp () p, rfl⟩
  obtain ⟨ψ, hψ⟩ := p1so_diffeo hsm hb fun y => by
    obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
    rw [hD]; exact hg.dinj p
  refine ⟨⟨ψ, fun q => ?_, by rw [hN, image_empty, nodes_spheres]⟩, fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 q
    set S : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y with hS
    set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ (G y) with hT
    have hTS : ∀ v, T (S v) = v := fun v => by
      have h1 := mfderiv_comp y ((ψ.contMDiff (G y)).mdifferentiableAt (by simp)) ((hsm y).mdifferentiableAt (by simp))
      have h2 : ψ ∘ G = id := funext hψ
      rw [h2, mfderiv_id] at h1
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
    have hSs : Surjective S := (LinearMap.injective_iff_surjective (f := (S : E2 →ₗ[ℝ] E2))).1 fun a b h => by rw [← hTS a, ← hTS b]; exact congrArg T h
    have hSJ : ∀ v, S ((spheres Unit).j.J y v) = X.j.J (G y) (S v) := fun v => by
      obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
      rw [hS, hD, hGs]
      exact hg.holo p v
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hSs w
    change T (X.j.J (G y) (S v)) = (spheres Unit).j.J (ψ (G y)) (T (S v))
    rw [← hSJ, hTS, hTS, hψ]
  · change ψ (m i) = sp () (p i)
    rw [← hgp]; exact hψ (sp () (p i))

/-- A connected surface without its nodal pairs. -/
def NodedSurface.plain (X : NodedSurface) [ConnectedSpace X.S] : NodalSurface 0 where
  S := X.S
  j := X.j
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := fun _ h => h.elim
  disjoint := fun _ h => h.elim
  marked_not_nodal i := i.elim0
  connected := Quot.mk_surjective.connectedSpace continuous_quot_mk

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}

/-- The domain is a sphere. -/
theorem IsThreePointSphere.simplyConnected (h : α.IsThreePointSphere) (x : α.dom.S) : SimplyConnectedSpace (connectedComponent x) := by
  have := h.conn
  have hc : ∀ x : α.dom.S, connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ
  have h1 := h.euler
  have hn : α.dom.nodalPts = ∅ := eq_empty_of_forall_notMem fun x ⟨p, hp, _⟩ => by rw [h.nodes] at hp; exact hp
  rw [nodalEuler, hn, empty_inter, ncard_empty] at h1
  have : Subsingleton (ConnectedComponents α.dom.S) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact ConnectedComponents.coe_eq_coe.2 ((hc a).trans (hc b).symm)⟩
  let C : ConnectedComponents α.dom.S := ConnectedComponents.mk x
  have h2 : halfEuler (univ : Set α.dom.S) = compWeight (C.out : α.dom.S) := by
    rw [halfEuler, show {C : ConnectedComponents α.dom.S | (C.out : α.dom.S) ∈ (univ : Set α.dom.S)} = {C} from eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun _ _ => Subsingleton.elim _ _⟩, finsum_mem_singleton]
  have h3 := simplyConnected_of_compWeight (p := (C.out : α.dom.S)) (by rw [← h2]; push_cast at h1; omega)
  rw [hc] at h3 ⊢
  exact h3

/-- **An automorphism which keeps three points is the identity.** -/
theorem IsThreePointSphere.eq_refl (h : α.IsThreePointSphere) (f : Iso α α) {x y z : α.dom.S} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : f.φ.φ x = x) (hy : f.φ.φ y = y) (hz : f.φ.φ z = z) : f = Iso.refl α := by
  have := h.conn
  have hc : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  let f' : (α.dom.plain).Iso (α.dom.plain) := ⟨f.φ.φ, f.φ.holo, fun i => i.elim0, image_empty _⟩
  refine Iso.ext (NodedSurface.Iso.ext fun w => ?_)
  exact eqOn_id_of_three_fixed (X := α.dom.plain) (p := x) (a := y) (b := z) (h.simplyConnected x) f' hx (hc ▸ mem_univ y) (hc ▸ mem_univ z) hxy.symm hxz.symm hyz hy hz w (hc ▸ mem_univ w)

/-- The three ends over different orbits. -/
theorem exists_ends {P₀ P₁ P₂ : orbits H} (hN : labels α.data.neg α.data.orbit = {some P₀, some P₁}) (hP : labels α.data.pos α.data.orbit = {some P₂}) (h01 : P₀ ≠ P₁) :
    ∃ x₀ x₁ x₂ : α.dom.S, α.data.neg = {x₀, x₁} ∧ α.data.pos = {x₂} ∧ α.data.orbit x₀ = some P₀ ∧ α.data.orbit x₁ = some P₁ ∧ α.data.orbit x₂ = some P₂ ∧ x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ := by
  have hB := α.isBuilding
  have m : ∀ {o}, o ∈ labels α.data.neg α.data.orbit ↔ _ := mem_labels hB.finite_neg
  obtain ⟨x₀, a1, a2⟩ := m.1 (by rw [hN]; simp : some P₀ ∈ _)
  obtain ⟨x₁, b1, b2⟩ := m.1 (by rw [hN]; simp : some P₁ ∈ _)
  have hne : x₀ ≠ x₁ := fun h => h01 (Option.some.inj (a2.symm.trans ((congrArg _ h).trans b2)))
  have c1 : α.data.neg.ncard = 2 := by rw [← card_labels hB.finite_neg α.data.orbit, hN]; rfl
  have c2 : α.data.pos.ncard = 1 := by rw [← card_labels hB.finite_pos α.data.orbit, hP]; rfl
  obtain ⟨x₂, h2⟩ := ncard_eq_one.1 c2
  have h3 : α.data.neg = {x₀, x₁} := (eq_of_subset_of_ncard_le (insert_subset a1 (singleton_subset_iff.2 b1)) (by rw [c1, ncard_pair hne]) hB.finite_neg).symm
  have hd := disjoint_left.1 hB.neg_pos
  obtain ⟨x, d1, d2⟩ := (mem_labels hB.finite_pos).1 (by rw [hP]; simp : some P₂ ∈ labels α.data.pos α.data.orbit)
  rw [h2] at d1
  obtain rfl : x = x₂ := d1
  exact ⟨x₀, x₁, x, h3, h2, a2, b2, d2, hne, fun h => hd a1 (by rw [h2, h]; rfl), fun h => hd b1 (by rw [h2, h]; rfl)⟩

/-- **There are no automorphisms except the identity**, if the three ends lie over different orbits. -/
theorem IsThreePointSphere.wt_eq_one (h : α.IsThreePointSphere) {P₀ P₁ P₂ : orbits H} (hN : labels α.data.neg α.data.orbit = {some P₀, some P₁}) (hP : labels α.data.pos α.data.orbit = {some P₂}) (h01 : P₀ ≠ P₁) : wt α = 1 := by
  obtain ⟨x₀, x₁, x₂, n, p, o₀, o₁, -, h1, h2, h3⟩ := exists_ends hN hP h01
  have key : ∀ f : Iso α α, f = Iso.refl α := fun f => by
    have ho := f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt
    have m : ∀ x ∈ α.data.neg, f.φ.φ x = x₀ ∨ f.φ.φ x = x₁ := fun x hx => by
      have h4 : f.φ.φ x ∈ α.data.neg := f.neg ▸ mem_image_of_mem _ hx
      rw [n] at h4; exact h4
    have g0 : f.φ.φ x₀ = x₀ := (m x₀ (by rw [n]; simp)).resolve_right fun h => h01 (Option.some.inj (o₀.symm.trans ((ho x₀).symm.trans ((congrArg _ h).trans o₁))))
    have g1 : f.φ.φ x₁ = x₁ := (m x₁ (by rw [n]; simp)).resolve_left fun h => h01 (Option.some.inj (o₀.symm.trans ((congrArg _ h).symm.trans ((ho x₁).trans o₁))))
    have g2 : f.φ.φ x₂ = x₂ := by
      have h4 : f.φ.φ x₂ ∈ α.data.pos := f.pos ▸ mem_image_of_mem _ (by rw [p]; rfl)
      rw [p] at h4; exact h4
    exact h.eq_refl f h1 h2 h3 g0 g1 g2
  have hc : Nat.card (Iso α α) = 1 := Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => (key f).trans (key g).symm⟩, ⟨Iso.refl α⟩⟩
  rw [wt, hc]; norm_num

end Building

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd Building
open EigenBasis.PantsLift (aM)

local notation "pt" => Pants.pt

/-! ## 2. The normal form -/

theorem no_iface {X : NodedSurface} {A : SL(2, ℤ)} {B : BuildingData (mappingTorusSH A) X} {δ : OrbitsStar (mappingTorusSH A) → ℝ} (hB : B.IsBuilding 3 δ) (ht : B.top = 0) (z z' : X.S) : ¬ B.IsIface z z' := fun h => by
  have h1 := h.2
  have h2 := hB.floor_le z
  have h3 := hB.floor_le z'
  omega

/-- With one floor the punctures are the free ones. -/
theorem punct_of_no_iface {X : NodedSurface} {A : SL(2, ℤ)} {B : BuildingData (mappingTorusSH A) X} (h : ∀ z z', ¬ B.IsIface z z') : B.posAll = B.pos ∧ B.negAll = B.neg ∧ B.punct = B.pos ∪ B.neg := by
  have h1 : B.posAll = B.pos := ext fun z => ⟨fun h' => h'.elim id fun ⟨z', h'⟩ => absurd h' (h z z'), Or.inl⟩
  have h2 : B.negAll = B.neg := ext fun z => ⟨fun h' => h'.elim id fun ⟨z', h'⟩ => absurd h' (h z' z), Or.inl⟩
  exact ⟨h1, h2, by rw [BuildingData.punct, h1, h2]⟩

theorem punct_eq_union : ({inft} ∪ {pt 0, pt 1} : Set dom.S) = punct := by
  rw [punct]; ext x; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto

namespace EigenBasis

variable {A : SL(2, ℤ)} (e : EigenBasis A) {δ : WeightSequence e.mappingTorusJ}

/-- **The normal form of a holomorphic sphere with three ends.** After an isomorphism of the domain with the sphere, with the ends at `0, 1, ∞`, and a shift of `a`, it is the curve of a `PantsLift`. -/
theorem exists_form {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (h3 : α.IsThreePointSphere) (ht : α.data.top = 0) {P₀ P₁ P₂ : orbits (mappingTorusSH A)}
    (hN : labels α.data.neg α.data.orbit = {some P₀, some P₁}) (hP : labels α.data.pos α.data.orbit = {some P₂}) (h01 : P₀ ≠ P₁) (T₀ : P₀.1.T = 1) (T₁ : P₁.1.T = 1) (T₂ : P₂.1.T = 2)
    (m₀ : ∃ γ ∈ P₀.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) 0) {v₁ : E3} (hv₁ : t v₁ = 0) (m₁ : ∃ γ ∈ P₁.1.reps, ∃ c, γ.1 c = proj (DeckGroup A) v₁) :
    ∃ (φ : dom.Iso α.dom) (L : e.PantsLift) (c : ℝ), (∃ d : DeckGroup A, L.v = mv d v₁) ∧ φ.φ ⁻¹' α.data.neg = {pt 0, pt 1} ∧ φ.φ ⁻¹' α.data.pos = {inft} ∧
      (∀ y ∉ punct, α.data.u (φ.φ y) = L.uM y ∧ α.data.a (φ.φ y) = aM y + c) ∧ ∀ x, α.data.area x = -(kap e.μ * (e.U L.v * e.S L.v)) := by
  obtain ⟨x₀, x₁, x₂, n, p, o₀, o₁, o₂, h1, h2, h4⟩ := exists_ends hN hP h01
  have := h3.conn
  have hin : Injective (![x₀, x₁, x₂] : Fin 3 → α.dom.S) := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm | exact h4 h | exact h4 h.symm)
  obtain ⟨p₀, hp₀⟩ : ∃ p, pt 0 = sp () p := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p, pt 1 = sp () p := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, inft = sp () p := ⟨_, rfl⟩
  have q1 : p₀ ≠ p₁ := fun h => zero_ne_one (α := ℂ) (pt_inj (hp₀.trans ((congrArg _ h).trans hp₁.symm)))
  have q2 : p₀ ≠ p₂ := fun h => pt_ne_inft 0 (hp₀.trans ((congrArg _ h).trans hp₂.symm))
  have q3 : p₁ ≠ p₂ := fun h => pt_ne_inft 1 (hp₁.trans ((congrArg _ h).trans hp₂.symm))
  have hin' : Injective (![p₀, p₁, p₂] : Fin 3 → S2) := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first | exact q1 h | exact q1 h.symm | exact q2 h | exact q2 h.symm | exact q3 h | exact q3 h.symm)
  obtain ⟨ψ, hψ⟩ := NodedSurface.exists_sphereIso_label (h3.simplyConnected x₀) (PreconnectedSpace.connectedComponent_eq_univ x₀) h3.nodes hin hin'
  let φ : dom.Iso α.dom := ψ.symm
  have hφ : ∀ x y, ψ.φ x = y → φ.φ y = x := fun x y h => h ▸ ψ.φ.symm_apply_apply x
  have e0 : φ.φ (pt 0) = x₀ := hφ _ _ ((hψ 0).trans hp₀.symm)
  have e1 : φ.φ (pt 1) = x₁ := hφ _ _ ((hψ 1).trans hp₁.symm)
  have e2 : φ.φ inft = x₂ := hφ _ _ ((hψ 2).trans hp₂.symm)
  have inj := φ.injective
  have hneg : φ.φ ⁻¹' α.data.neg = {pt 0, pt 1} := by
    ext y; rw [n, mem_preimage, mem_insert_iff, mem_singleton_iff, mem_insert_iff, mem_singleton_iff, ← e0, ← e1, inj.eq_iff, inj.eq_iff]
  have hpos : φ.φ ⁻¹' α.data.pos = {inft} := by
    ext y; rw [p, mem_preimage, mem_singleton_iff, mem_singleton_iff, ← e2, inj.eq_iff]
  let β := α.transport le_rfl (δ.δ 0).pos dom φ
  have hβ : β.IsHolomorphic := (α.transportIso le_rfl (δ.δ 0).pos dom φ).isHolomorphic_iff.2 hα
  have hBβ := β.isBuilding
  have hif := no_iface hBβ ht
  have hp3 := punct_of_no_iface hif
  have hpA : β.data.posAll = {inft} := hp3.1.trans hpos
  have hnA : β.data.negAll = {pt 0, pt 1} := hp3.2.1.trans hneg
  have hpu : β.data.punct = punct := hp3.2.2.trans ((congrArg₂ (fun S T : Set dom.S => S ∪ T) hpos hneg).trans punct_eq_union)
  have hnd : ∀ y, y ∉ β.dom.nodalPts := fun y h => by
    rw [show β.dom.nodalPts = ∅ from nodalPts_spheres] at h; exact h
  have hsm : ∀ y ∉ punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ β.data.a y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ β.data.u y := fun y hy =>
    hβ.contMDiffAt fun h => (mem_pts_ends.1 h).elim (fun h => hy (hpu ▸ h)) (hnd y)
  have hnear : ∀ x : dom.S, ∀ᶠ y in 𝓝[≠] x, y ∉ punct := fun x => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((finite_punct.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (show x ∈ (punct \ {x})ᶜ from fun h => h.2 rfl)), self_mem_nhdsWithin] with y h1 h2 h3
    exact h1 ⟨h3, h2⟩
  have hend : ∀ {ε : ℝ} (_ : IsEndSign ε) {x : dom.S} (_ : x ∈ punct) {P : orbits (mappingTorusSH A)} (_ : dom.HasEnd 3 ((δ.δ 0).δ (some P)) ε P.1 β.data.a β.data.u x),
      ∃ c, ∃ γ ∈ P.1.reps, dom.EndRep 3 ((δ.δ 0).δ (some P)) ε P.1 β.data.a β.data.u (chP x) c γ := fun {ε} hε {x} hx {P} h =>
    h.read hε (by norm_num) ((δ.δ 0).pos _).le ((δ.δ 0).lt _) ((hnear x).mono fun y hy => (hsm y hy).1.continuousAt) ((hnear x).mono fun y hy => (hsm y hy).2.continuousAt) (Pants.exists_end hx).1
  have hM : e.PantsMap P₀.1 P₁.1 P₂.1 ((δ.δ 0).δ (some P₀)) ((δ.δ 0).δ (some P₁)) ((δ.δ 0).δ (some P₂)) β.data.a β.data.u :=
    ⟨fun y hy => (hsm y hy).1, fun y hy => (hsm y hy).2, fun y hy v => hβ y (hpu ▸ hy) (hnd y) v, T₀, T₁, T₂,
      hend (Or.inr rfl) (by simp [punct]) (hBβ.end_neg (pt 0) (hnA.symm.subset (Or.inl rfl)) P₀ ((congrArg α.data.orbit e0).trans o₀)),
      hend (Or.inr rfl) (by simp [punct]) (hBβ.end_neg (pt 1) (hnA.symm.subset (Or.inr rfl)) P₁ ((congrArg α.data.orbit e1).trans o₁)),
      hend (Or.inl rfl) (by simp [punct]) (hBβ.end_pos inft (hpA.symm.subset rfl) P₂ ((congrArg α.data.orbit e2).trans o₂))⟩
  obtain ⟨L, c, hd, hL⟩ := hM.exists_pantsLift ⟨(δ.δ 0).pos _, (δ.δ 0).pos _, (δ.δ 0).pos _⟩ P₀.2 P₁.2 P₂.2 m₀ hv₁ m₁
  refine ⟨φ, L, c, hd, hneg, hpos, hL, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := φ.surjective x
  refine (BuildingData.IsBuilding.area_pull φ α.isBuilding le_rfl (δ.δ 0).pos y).symm.trans ?_
  have h5 : β.data.area y = Xs.surfaceIntegral (areaF e.μ (Real.exp (-e.μ * L.θ) * e.U L.v) (Real.exp (e.μ * L.θ) * e.S L.v) L.ξ) := by
    change Xs.surfaceIntegral ((connectedComponent y).indicator (pullOm (mappingTorusSH A).om β.data.u)) = _
    rw [PantsLift.component_univ, indicator_univ]
    refine surfaceIntegral_congr_finite (X := Xs) finite_punct fun y hy => ?_
    have h6 : β.data.u =ᶠ[𝓝 y] L.uM := Filter.mem_of_superset (finite_punct.isClosed.isOpen_compl.mem_nhds hy) fun w hw => (hL w hw).1
    exact (pullOm_congr h6).trans (L.pullOm_uM hy)
  refine h5.trans (L.sol.energy.2.trans ?_)
  have h7 : Real.exp (-e.μ * L.θ) * Real.exp (e.μ * L.θ) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -(kap e.μ * (e.U L.v * e.S L.v)) * h7

end EigenBasis

/-! ## 3. Uniqueness -/

variable {e : EigenBasis mat1134} {δ : WeightSequence e.mappingTorusJ} {P₀ P₁ P₂ : orbits (mappingTorusSH mat1134)}

/-- **The class** of genus `0` with the lower ends `P₀, P₁`, the upper end `P₂`, without marked points, of area `1/21`. -/
def pantsClass (P₀ P₁ P₂ : orbits (mappingTorusSH mat1134)) : BClass (mappingTorusSH mat1134) := (({0}, 0, {some P₀, some P₁}, {some P₂}), 1 / 21)

theorem pantsClass_mem : pantsClass P₀ P₁ P₂ ∈ threeEnds (mappingTorusSH mat1134) := ⟨rfl, rfl, rfl, by change (0 : ℝ) < 1 / 21; norm_num, by change (1 / 21 : ℝ) < 1; norm_num⟩

/-- The orbits through `(0, 0)` and `(1/3, 0)` are different. -/
theorem IsLineOrbit.ne_third (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) : P₀ ≠ P₁ := by
  rintro rfl
  obtain ⟨-, γ, hγ, c, hc⟩ := h₀
  obtain ⟨-, -, h2⟩ := EigenBasis.closed_of_orbit P₀.2 ⟨γ, hγ, c, hc⟩
  obtain ⟨-, γ', hγ', c', hc'⟩ := h₁
  obtain ⟨r, hr⟩ := h2 γ' hγ' c'
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (hr.symm.trans hc')
  have hx := congrArg E3.x hg
  have h3 : E3.x (g • (E3.mk 0 (1 / 3) 0)) = (mat1134 ^ g.k) 0 0 * (1 / 3) + (mat1134 ^ g.k) 0 1 * 0 + g.m := rfl
  have h4 : E3.x (E3.mk 0 0 0 + r • dt) = 0 + r * E3.x dt := rfl
  rw [h3, h4, x_dt] at hx
  have h5 : ((mat1134 ^ g.k) 0 0 + 3 * g.m : ℝ) = 0 := by linarith
  have h6 : (mat1134 ^ g.k) 0 0 + 3 * g.m = 0 := by exact_mod_cast h5
  have := (col_mod g.k).1
  omega

/-- **Uniqueness**: two holomorphic buildings of the class `pantsClass` for the orbits through `(0, 0)`, `(1/3, 0)`, `(2/21, 1/7)` are isomorphic. -/
theorem nonempty_iso_pants (hC : UnstableAreaGE δ 1) (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7))
    {α β : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (hβ : β.IsHolomorphic) (cα : α.cls = pantsClass P₀ P₁ P₂) (cβ : β.cls = pantsClass P₀ P₁ P₂) : Nonempty (Building.Iso α β) := by
  have h01 := h₀.ne_third h₁
  have hz : E3.mk 0 0 0 = 0 := ext' rfl rfl rfl
  have key : ∀ {α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ}, α.IsHolomorphic → α.cls = pantsClass P₀ P₁ P₂ → α.data.top = 0 ∧ α.data.mark = ∅ ∧
      ∃ (φ : dom.Iso α.dom) (L : e.PantsLift) (c : ℝ) (j : ℤ), L.v = mapL (mat1134 ^ j) (E3.mk 0 (1 / 3) 0) ∧ e.U L.v * e.S L.v ≠ 0 ∧ φ.φ ⁻¹' α.data.neg = {pt 0, pt 1} ∧ φ.φ ⁻¹' α.data.pos = {inft} ∧
        ∀ y ∉ punct, α.data.u (φ.φ y) = L.uM y ∧ α.data.a (φ.φ y) = aM y + c := fun {α} hα cα => by
    obtain ⟨a1, a2, a3, -⟩ := isThreePointSphere_of_mem_threeEnds hC hα (cα ▸ pantsClass_mem)
    obtain ⟨φ, L, c, ⟨d, hd⟩, b1, b2, b3, b4⟩ := e.exists_form hα a1 a3 (congrArg (fun t => t.1.2.2.1) cα) (congrArg (fun t => t.1.2.2.2) cα) h01 (h₀.1.trans Nat.cast_one) (h₁.1.trans Nat.cast_one) (h₂.1.trans (by norm_num))
      (hz ▸ h₀.2) (v₁ := E3.mk 0 (1 / 3) 0) rfl h₁.2
    have hA : -(kap e.μ * (e.U L.v * e.S L.v)) = 1 / 21 := by
      have := a1.conn
      rw [← b4 (φ.φ (pt 0))]
      change α.data.partArea (connectedComponent _) = _
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact congrArg (fun t => t.2) cα
    obtain ⟨j, hj⟩ := exists_zpow_v e L.t_v hd hA
    exact ⟨a3, a2, φ, L, c, j, hj, fun h => by rw [h, mul_zero, neg_zero] at hA; norm_num at hA, b1, b2, b3⟩
  obtain ⟨tα, mα, φ, L, c, j, hj, h0, n1, p1, u1⟩ := key hα cα
  obtain ⟨tβ, mβ, φ', L', c', j', hj', -, n2, p2, u2⟩ := key hβ cβ
  have hu := L.uM_eq (L' := L') (i := j' - j) (by rw [hj, hj', ← mapL_mul, ← zpow_add, sub_add_cancel]) h0
  let α' := α.transport le_rfl (δ.δ 0).pos dom φ
  let β' := β.transport le_rfl (δ.δ 0).pos dom φ'
  have hfl : ∀ {γ : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ}, γ.data.top = 0 → ∀ x, γ.data.floor x = 0 := fun {γ} h x => Nat.le_zero.1 ((γ.isBuilding.floor_le x).trans h.le)
  have hifα := no_iface α'.isBuilding tα
  have hifβ := no_iface β'.isBuilding tβ
  have hpA : α'.data.punct = punct := (punct_of_no_iface hifα).2.2.trans ((congrArg₂ (fun S T : Set dom.S => S ∪ T) p1 n1).trans punct_eq_union)
  have hr : α'.data.Rel β'.data := by
    refine ⟨n2.trans n1.symm, ?_, p2.trans p1.symm, funext fun x => (hfl tβ _).trans (hfl tα _).symm, ?_, fun x hx => ?_, fun _ => c' - c, fun x hx => ?_⟩
    · change φ'.φ ⁻¹' β.data.mark = φ.φ ⁻¹' α.data.mark
      rw [mα, mβ, preimage_empty, preimage_empty]
    · funext z z'
      rw [α'.isBuilding.angle_empty z z' (hifα z z')]
      exact β'.isBuilding.angle_empty z z' (hifβ z z')
    · rw [hpA] at hx
      exact (u2 x hx).1.trans ((hu x hx).trans (u1 x hx).1.symm)
    · rw [hpA] at hx
      change β.data.a (φ'.φ x) = α.data.a (φ.φ x) + (c' - c)
      rw [(u2 x hx).2, (u1 x hx).2]; ring
  have hq : β'.data.pull (NodedSurface.Iso.refl β'.dom) = β'.data := BuildingData.pull_refl _
  have g : Building.Iso α' β' := Iso.ofRel (α := α') (β := β') (NodedSurface.Iso.refl β'.dom) (hq.symm ▸ hr)
  exact ⟨((α.transportIso le_rfl (δ.δ 0).pos dom φ).symm.trans g).trans (β.transportIso le_rfl (δ.δ 0).pos dom φ')⟩

end SFT
