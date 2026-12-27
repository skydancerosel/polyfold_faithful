import SFT.Building.StraightenSplit
import SFT.Building.DropCylinderAngle

/-!
# Decomposition of the members of a uniformizing family: the trivial cylinders are removed

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17.

In the decomposition `Θ_y : ⨆ β_b(y) → α_{(a, v)}` of `StraightenSplit` some of the surfaces `Z_b` are spheres without nodal pairs, cut from the rest at exactly two points `e₁(b)`, `e₂(b)`, with a global
coordinate `φ` at `e₁(b)` and `φ' = 1/φ` at `e₂(b)`, such that the coordinates of the gluing are `d₁ φ` and `d₂ φ'`.

* `CylPieces`, `CylPieces.IsCyls`: these data.
* `CylPieces.isCyl`, `CylPieces.cylHyp`: they satisfy the hypotheses of `CylHyp.exists_dropAll`, with `s² = d₁ d₂`; `1 ≤ |s|` holds because the two discs are disjoint.
* **`VaryGluing.exists_split_drop`**: `α_{(a, v)}` is glued from the other pieces alone, at the ends which are joined by chains of cylinders; the constants are the products along the chains, and the
  gluing map is holomorphic, and equal to `Θ_y` at the points of its domain which do not lie on the cylinders.
* `CylPieces.contDiffAt_pairs`: the new constants are smooth functions of `y`, also where constants are `0`.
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

/-! ## 1. Holomorphic functions and the inverse of a coordinate -/

section Hol

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]

/-- `H` is holomorphic at `p` for the structure `k`. -/
def HolFun (k : AlmostComplexStructure E2 M) (H : M → ℂ) (p : M) : Prop :=
  ∃ T : E2 →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) H p T ∧ ∀ v, T (k.J p v) = Complex.I * T v

theorem HolFun.comp {k : AlmostComplexStructure E2 M} {H : M → ℂ} {p : M} (h : HolFun k H p) {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g (H p)) : HolFun k (fun q => g (H q)) p := by
  obtain ⟨T, h1, h2⟩ := h
  have a2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (H p) (fderiv ℝ g (H p)) := (hg.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt
  have a4 : ∀ v : ℂ, fderiv ℝ g (H p) v = deriv g (H p) * v := fun v => by
    rw [hg.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  refine ⟨(fderiv ℝ g (H p)).comp T, a2.comp p h1, fun v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [h2, a4, a4, mul_left_comm]

theorem HolFun.congr {k : AlmostComplexStructure E2 M} {H H' : M → ℂ} {p : M} (h : HolFun k H p) (e : H' =ᶠ[𝓝 p] H) : HolFun k H' p := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1.congr_of_eventuallyEq e, h2⟩

/-- A holomorphic function put into the inverse of a holomorphic coordinate. -/
theorem HolFun.intertwines_symm {k : AlmostComplexStructure E2 M} {H : M → ℂ} {p : M} (h : HolFun k H p) {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm φ.target) (ht : H p ∈ φ.target) : Intertwines k X.j (fun q => φ.symm (H q)) p := by
  obtain ⟨T, h1, h2⟩ := h
  have hsm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (H p) := (hs.contMDiffAt (φ.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hy := φ.map_target ht
  have hφd := (hφ.2.2 _ hy).1
  let A : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm (H p))
  let C : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (H p)
  have hid : ∀ w : ℂ, A (C w) = w := by
    have h3 := mfderiv_comp (H p) hφd hsm
    have hev : ((φ : X.S → ℂ) ∘ (φ.symm : ℂ → X.S)) =ᶠ[𝓝 (H p)] id := by
      filter_upwards [φ.open_target.mem_nhds ht] with ζ' hζ' using φ.right_inv hζ'
    have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((φ : X.S → ℂ) ∘ (φ.symm : ℂ → X.S)) (H p) = ContinuousLinearMap.id ℝ ℂ := by
      rw [hev.mfderiv_eq, mfderiv_id]; rfl
    intro w
    exact congrArg (fun L => L w) (h3.symm.trans h4)
  have hinj : Injective A := by
    have hsurj : Surjective A := fun w => ⟨_, hid w⟩
    have hfin : Module.finrank ℝ E2 = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := (A : E2 →ₗ[ℝ] ℂ))).2 hsurj
  have hj : ∀ v, A (X.j.J (φ.symm (H p)) v) = Complex.I * A v := (hφ.2.2 _ hy).2
  refine ⟨C.comp T, hsm.hasMFDerivAt.comp p h1, fun v => hinj ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [hj, hid, hid, h2]

end Hol

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} {K : Type} [Finite K] {X : NodalSurface 0} {Z : K → NodalSurface 0}

/-! ## 2. The cylinders -/

/-- **Data for the pieces which are trivial cylinders**: the two ends, the coordinates `φ`, `φ'`, the factors `d₁, d₂` of the discs, and `s` with `s² = d₁ d₂`. -/
structure CylPieces (X : NodalSurface 0) (Z : K → NodalSurface 0) where
  e₁ : K → nodalPts X
  e₂ : K → nodalPts X
  φ : ∀ b, OpenPartialHomeomorph (Z b).S ℂ
  φ' : ∀ b, OpenPartialHomeomorph (Z b).S ℂ
  d₁ : K → ℂ
  d₂ : K → ℂ
  s : K → ℂ

/-- A piece with the complex structure `k`. -/
abbrev pieceJ (Z : K → NodalSurface 0) (b : K) (k : AlmostComplexStructure E2 (Z b).S) : NodedSurface := ofNodal { Z b with j := k }

/-- **The pieces in the list `l` are trivial cylinders**: spheres without nodal pairs, with exactly two cut points, on which the coordinates are `d₁ φ` and `d₂ φ'`, `φ' = 1/φ`. `up` tells whether a cut
point is an upper end, `ℓ` is the number of its floor. -/
structure CylPieces.IsCyls (𝒞 : CylPieces X Z) {κ : (NodedSurface.sigma Z).S → X.S} (hκ : IsCut X Z κ) (𝒟 : SmallDiskStructure X) (h : nodalPts X → X.S → ℂ) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S)
    (up : nodalPts X → Prop) (ℓ : nodalPts X → ℤ) (l : List K) : Prop where
  nodup : l.Nodup
  up_partner : ∀ x ∉ IsCut.inner κ hκ, (up (partner x) ↔ ¬ up x)
  lt : ∀ x ∉ IsCut.inner κ hκ, up x → ℓ x < ℓ (partner x)
  nodes : ∀ b ∈ l, (Z b).nodes = ∅
  coord : ∀ b ∈ l, (pieceJ Z b (k' b)).IsCylCoord ((𝒞.φ b).symm 0) ((𝒞.φ' b).symm 0) (𝒞.φ b) (𝒞.φ' b)
  smooth₁ : ∀ b ∈ l, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (𝒞.φ b).symm
  smooth₂ : ∀ b ∈ l, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (𝒞.φ' b).symm
  pt₁ : ∀ b ∈ l, κ ⟨b, (𝒞.φ b).symm 0⟩ = (𝒞.e₁ b).1
  pt₂ : ∀ b ∈ l, κ ⟨b, (𝒞.φ' b).symm 0⟩ = (𝒞.e₂ b).1
  only : ∀ b ∈ l, ∀ (x : nodalPts X) (p : (Z b).S), κ ⟨b, p⟩ = x.1 → x = 𝒞.e₁ b ∨ x = 𝒞.e₂ b
  not_up₁ : ∀ b ∈ l, ¬ up (𝒞.e₁ b)
  up₂ : ∀ b ∈ l, up (𝒞.e₂ b)
  le : ∀ b ∈ l, ℓ (𝒞.e₁ b) ≤ ℓ (𝒞.e₂ b)
  d₁_ne : ∀ b ∈ l, 𝒞.d₁ b ≠ 0
  d₂_ne : ∀ b ∈ l, 𝒞.d₂ b ≠ 0
  s_sq : ∀ b ∈ l, 𝒞.s b ^ 2 = 𝒞.d₁ b * 𝒞.d₂ b
  disc₁ : ∀ b ∈ l, ∀ t : ℂ, κ ⟨b, (𝒞.φ b).symm t⟩ ∈ 𝒟.disk (𝒞.e₁ b) 1 ↔ ‖𝒞.d₁ b * t‖ < 1
  disc₂ : ∀ b ∈ l, ∀ t : ℂ, κ ⟨b, (𝒞.φ' b).symm t⟩ ∈ 𝒟.disk (𝒞.e₂ b) 1 ↔ ‖𝒞.d₂ b * t‖ < 1
  val₁ : ∀ b ∈ l, ∀ t : ℂ, ‖𝒞.d₁ b * t‖ < 1 → h (𝒞.e₁ b) (κ ⟨b, (𝒞.φ b).symm t⟩) = 𝒞.d₁ b * t
  val₂ : ∀ b ∈ l, ∀ t : ℂ, ‖𝒞.d₂ b * t‖ < 1 → h (𝒞.e₂ b) (κ ⟨b, (𝒞.φ' b).symm t⟩) = 𝒞.d₂ b * t

namespace CylPieces

variable (𝒞 : CylPieces X Z)

/-- The cylinders in a space `S'` to which the pieces are mapped by `π`. -/
def fam {S' : Type} (π : (NodedSurface.sigma Z).S → S') : CylFamily S' (nodalPts X) K where
  C b := range fun p : (Z b).S => π ⟨b, p⟩
  e₁ := 𝒞.e₁
  e₂ := 𝒞.e₂
  g₁ b t := π ⟨b, (𝒞.φ b).symm (𝒞.s b / 𝒞.d₁ b * t)⟩
  g₂ b t := π ⟨b, (𝒞.φ' b).symm (𝒞.s b / 𝒞.d₂ b * t)⟩
  s := 𝒞.s

/-- The pairs which remain, with the products of the constants. -/
def pairs (l : List K) (𝔓 : EndPairs (nodalPts X)) : EndPairs (nodalPts X) := 𝔓.dropAll (𝒞.fam id) l

theorem dropAll_eq {S' : Type} (π : (NodedSurface.sigma Z).S → S') (l : List K) : ∀ 𝔓 : EndPairs (nodalPts X), 𝔓.dropAll (𝒞.fam π) l = 𝒞.pairs l 𝔓 := by
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih => exact fun 𝔓 => ih _

theorem chain_eq {S' : Type} (π : (NodedSurface.sigma Z).S → S') {𝔓 : EndPairs (nodalPts X)} {e e' : nodalPts X} {c : ℂ} {l : List K} (h : EndChain 𝔓 (𝒞.fam π) e e' c l) : EndChain 𝔓 (𝒞.fam id) e e' c l := by
  induction h with
  | base he => exact .base _ he
  | up i _ ih => exact .up (𝒵 := 𝒞.fam id) i ih
  | down i _ ih => exact .down (𝒵 := 𝒞.fam id) i ih

/-- **The new constants are smooth functions of the parameters**, also where constants are `0`. -/
theorem contDiffAt_pairs {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {w₀ : W} (l : List K) {c : W → X.nodes → ℂ} (hc : ∀ e, ContDiffAt ℝ ∞ (fun w => c w e) w₀) (A : Set (nodalPts X)) (x : nodalPts X) :
    ContDiffAt ℝ ∞ (fun w => (𝒞.pairs l ((nodalPairs X (c w)).without A)).c x) w₀ :=
  EndPairs.contDiffAt_dropAll (𝒵 := 𝒞.fam id) (A := univ \ A) (σ := partner) (c := fun w x => c w (nodeOf x)) l (fun x => hc (nodeOf x)) x

variable {𝒞} {κ : (NodedSurface.sigma Z).S → X.S} {hκ : IsCut X Z κ} {𝒟 : SmallDiskStructure X} {h : nodalPts X → X.S → ℂ} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S}
  {up : nodalPts X → Prop} {ℓ : nodalPts X → ℤ} {l : List K}

namespace IsCyls

variable (H : 𝒞.IsCyls hκ 𝒟 h k' up ℓ l) {b : K} (hb : b ∈ l)

include H hb

theorem connected : ConnectedSpace (Z b).S := by
  have h1 := (Z b).connected
  have h2 : ∀ x y : (Z b).S, ¬ s(x, y) ∈ (Z b).nodes := fun x y => by rw [H.nodes b hb]; exact notMem_empty _
  let f : Quot (fun x y : (Z b).S => s(x, y) ∈ (Z b).nodes) → (Z b).S := Quot.lift id fun x y hxy => absurd hxy (h2 x y)
  have hf : Continuous f := continuous_quot_lift _ continuous_id
  have hs : Surjective f := fun x => ⟨Quot.mk _ x, rfl⟩
  exact hs.connectedSpace hf

theorem ne_ends : 𝒞.e₁ b ≠ 𝒞.e₂ b := fun e => H.not_up₁ b hb (e ▸ H.up₂ b hb)

theorem s_ne : 𝒞.s b ≠ 0 := fun e => mul_ne_zero (H.d₁_ne b hb) (H.d₂_ne b hb) (by rw [← H.s_sq b hb, e]; ring)

/-- The ends of a cylinder are cut points. -/
theorem notMem_inner {x : nodalPts X} {p : (Z b).S} (hx : κ ⟨b, p⟩ = x.1) : x ∉ IsCut.inner κ hκ := fun hi => by
  obtain ⟨b', y, rfl⟩ := hκ.mem_inner.1 hi
  have h1 : (⟨b, p⟩ : (NodedSurface.sigma Z).S) = ⟨b', y.1⟩ := hκ.emb.injective hx
  obtain rfl : b = b' := congrArg Sigma.fst h1
  obtain ⟨e, he, -⟩ := y.2
  rw [H.nodes b hb] at he
  exact he

theorem symm_eq_iff (a c : ℂ) : (𝒞.φ b).symm a = (𝒞.φ' b).symm c ↔ a * c = 1 := by
  have C := H.coord b hb
  have h1 : ∀ t, t ∈ (𝒞.φ b).target := fun t => C.target ▸ mem_univ t
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨fun e => ?_, fun e => by simp at e⟩
    have h2 : (𝒞.φ b).symm a ∈ (𝒞.φ b).source := (𝒞.φ b).map_target (h1 a)
    have h3 : (𝒞.φ b).source = connectedComponent ((𝒞.φ b).symm 0) \ {(𝒞.φ' b).symm 0} := C.source
    rw [h3] at h2
    exact absurd e h2.2
  · have h2 : (𝒞.φ' b).symm c = (𝒞.φ b).symm c⁻¹ := C.inv c hc
    rw [h2]
    refine ⟨fun e => ?_, fun e => by rw [eq_inv_of_mul_eq_one_left e]⟩
    rw [(𝒞.φ b).symm.injOn (h1 a) (h1 _) e, inv_mul_cancel₀ hc]

theorem cover (p : (Z b).S) : p = (𝒞.φ' b).symm 0 ∨ ∃ t, p = (𝒞.φ b).symm t := by
  have C := H.coord b hb
  have := H.connected hb
  rcases eq_or_ne p ((𝒞.φ' b).symm 0) with e | e
  · exact Or.inl e
  · have h3 : (𝒞.φ b).source = connectedComponent ((𝒞.φ b).symm 0) \ {(𝒞.φ' b).symm 0} := C.source
    have h4 : p ∈ (𝒞.φ b).source := by
      rw [h3]; exact ⟨PreconnectedSpace.connectedComponent_eq_univ (X := (Z b).S) _ ▸ mem_univ p, e⟩
    exact Or.inr ⟨𝒞.φ b p, ((𝒞.φ b).left_inv h4).symm⟩

theorem cover' (p : (Z b).S) : p = (𝒞.φ b).symm 0 ∨ ∃ t, p = (𝒞.φ' b).symm t := by
  rcases H.cover hb p with rfl | ⟨t, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · rcases eq_or_ne t 0 with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr ⟨t⁻¹, (H.symm_eq_iff hb _ _).2 (mul_inv_cancel₀ ht)⟩

end IsCyls

/-- **The cylinders after a map `π` which glues nothing on them.** -/
theorem IsCyls.isCyl (H : 𝒞.IsCyls hκ 𝒟 h k' up ℓ l) {b : K} (hb : b ∈ l) {S' : Type} {π : (NodedSurface.sigma Z).S → S'} {𝔇 : EndDiscs S' (nodalPts X)}
    {G : Set (NodedSurface.sigma Z).S} (hG : ∀ p, (⟨b, p⟩ : (NodedSurface.sigma Z).S) ∈ G) (hG' : ∀ x ∉ IsCut.inner κ hκ, κ ⁻¹' 𝒟.disk x 1 ⊆ G)
    (hπ : ∀ p, ∀ q ∈ G, π ⟨b, p⟩ = π q → q = ⟨b, p⟩) (hD : ∀ x, 𝔇.D x = π '' (κ ⁻¹' 𝒟.disk x 1)) (hh : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ 𝒟.disk x 1 → 𝔇.h x (π p) = h x (κ p)) :
    𝔇.IsCyl ((𝒞.fam π).C b) (𝒞.e₁ b) (𝒞.e₂ b) ((𝒞.fam π).g₁ b) ((𝒞.fam π).g₂ b) (𝒞.s b) := by
  have hs := H.s_ne hb
  have h1 := H.d₁_ne b hb
  have h2 := H.d₂_ne b hb
  have C := H.coord b hb
  have t1 : ∀ t, t ∈ (𝒞.φ b).target := fun t => C.target ▸ mem_univ t
  have t2 : ∀ t, t ∈ (𝒞.φ' b).target := fun t => C.target' ▸ mem_univ t
  have m1 : 𝒞.s b / 𝒞.d₁ b ≠ 0 := div_ne_zero hs h1
  have m2 : 𝒞.s b / 𝒞.d₂ b ≠ 0 := div_ne_zero hs h2
  have e1 : ∀ t, 𝒞.d₁ b * (𝒞.s b / 𝒞.d₁ b * t) = 𝒞.s b * t := fun t => by field_simp
  have e2 : ∀ t, 𝒞.d₂ b * (𝒞.s b / 𝒞.d₂ b * t) = 𝒞.s b * t := fun t => by field_simp
  have mD : ∀ x ∉ IsCut.inner κ hκ, ∀ p, π ⟨b, p⟩ ∈ 𝔇.D x ↔ κ ⟨b, p⟩ ∈ 𝒟.disk x 1 := fun x hx p => by
    rw [hD]
    refine ⟨?_, fun hp => ⟨_, hp, rfl⟩⟩
    rintro ⟨q, hq, e⟩
    rw [hπ p q (hG' x hx hq) e.symm] at hq; exact hq
  have i1 := H.notMem_inner hb (H.pt₁ b hb)
  have i2 := H.notMem_inner hb (H.pt₂ b hb)
  have key : ∀ t u, (𝒞.fam π).g₁ b t = (𝒞.fam π).g₂ b u ↔ t * u = 1 := fun t u => by
    have h3 : (𝒞.fam π).g₁ b t = (𝒞.fam π).g₂ b u ↔ (𝒞.φ b).symm (𝒞.s b / 𝒞.d₁ b * t) = (𝒞.φ' b).symm (𝒞.s b / 𝒞.d₂ b * u) :=
      ⟨fun e => (sigma_mk_injective (β := fun c => (Z c).S) (hπ _ _ (hG _) e)).symm, fun e => congrArg (fun p => π ⟨b, p⟩) e⟩
    rw [h3, H.symm_eq_iff hb]
    have h4 : 𝒞.s b / 𝒞.d₁ b * t * (𝒞.s b / 𝒞.d₂ b * u) = t * u := by
      have := H.s_sq b hb
      field_simp
      rw [this]; ring
    rw [h4]
  have d1 : ∀ t, (𝒞.fam π).g₁ b t ∈ 𝔇.D (𝒞.e₁ b) ↔ ‖𝒞.s b * t‖ < 1 := fun t => by
    refine (mD _ i1 _).trans ((H.disc₁ b hb _).trans ?_); rw [e1]
  have d2 : ∀ t, (𝒞.fam π).g₂ b t ∈ 𝔇.D (𝒞.e₂ b) ↔ ‖𝒞.s b * t‖ < 1 := fun t => by
    refine (mD _ i2 _).trans ((H.disc₂ b hb _).trans ?_); rw [e2]
  have sub : ∀ (x : nodalPts X) (p₀ : (Z b).S), κ ⟨b, p₀⟩ = x.1 → 𝔇.D x ⊆ (𝒞.fam π).C b := fun x p₀ hx => by
    rw [hD]
    rintro _ ⟨q, hq, rfl⟩
    have h3 : 𝒟.cdisk x 1 ⊆ range (fun p => κ ⟨b, p⟩) :=
      (𝒟.isPreconnected_cdisk x).subset_isClopen (hκ.isEmb b).isClopen_range ⟨_, 𝒟.self_mem_cdisk _ zero_le_one, ⟨p₀, hx⟩⟩
    obtain ⟨p, hp⟩ := h3 (disk_subset_cdisk _ _ hq)
    exact ⟨p, congrArg π (hκ.emb.injective hp)⟩
  refine ⟨?_, sub _ _ (H.pt₁ b hb), sub _ _ (H.pt₂ b hb), fun t => mem_range_self _, fun t => mem_range_self _, fun t u e => ?_, fun t u e => ?_, key, ?_, ?_, d1, d2, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hlt
    have h3 : ‖𝒞.s b * 1‖ < 1 := by rw [mul_one]; exact not_le.1 hlt
    have h4 := (H.disc₁ b hb (𝒞.s b / 𝒞.d₁ b * 1)).2 (by rw [e1]; exact h3)
    have h5 := (H.disc₂ b hb (𝒞.s b / 𝒞.d₂ b * 1)).2 (by rw [e2]; exact h3)
    have h6 := sigma_mk_injective (β := fun c => (Z c).S) (hπ _ _ (hG _) ((key 1 1).2 (mul_one 1)))
    rw [h6] at h5
    exact H.ne_ends hb (eq_of_mem (disk_subset_cdisk _ _ h4) (disk_subset_cdisk _ _ h5))
  · have h3 := sigma_mk_injective (β := fun c => (Z c).S) (hπ _ _ (hG _) e)
    exact (mul_left_cancel₀ m1 ((𝒞.φ b).symm.injOn (t1 _) (t1 _) h3)).symm
  · have h3 := sigma_mk_injective (β := fun c => (Z c).S) (hπ _ _ (hG _) e)
    exact (mul_left_cancel₀ m2 ((𝒞.φ' b).symm.injOn (t2 _) (t2 _) h3)).symm
  · rintro _ ⟨p, rfl⟩
    rcases H.cover hb p with rfl | ⟨t, rfl⟩
    · exact Or.inl (by simp [fam])
    · exact Or.inr ⟨(𝒞.s b / 𝒞.d₁ b)⁻¹ * t, by simp only [fam]; rw [mul_inv_cancel_left₀ m1]⟩
  · rintro _ ⟨p, rfl⟩
    rcases H.cover' hb p with rfl | ⟨t, rfl⟩
    · exact Or.inl (by simp [fam])
    · exact Or.inr ⟨(𝒞.s b / 𝒞.d₂ b)⁻¹ * t, by simp only [fam]; rw [mul_inv_cancel_left₀ m2]⟩
  · have h3 := (mD _ i1 _).1 ((d1 t).2 ht)
    refine (hh _ i1 _ h3).trans ((H.val₁ b hb _ (by rw [e1]; exact ht)).trans (e1 t))
  · have h3 := (mD _ i2 _).1 ((d2 t).2 ht)
    refine (hh _ i2 _ h3).trans ((H.val₂ b hb _ (by rw [e2]; exact ht)).trans (e2 t))

/-- **The hypotheses of `CylHyp.exists_dropAll`.** -/
theorem IsCyls.cylHyp (H : 𝒞.IsCyls hκ 𝒟 h k' up ℓ l) {c : X.nodes → ℂ} {S' : Type} {π : (NodedSurface.sigma Z).S → S'} {𝔇 : EndDiscs S' (nodalPts X)}
    {G : Set (NodedSurface.sigma Z).S} (hG : ∀ b ∈ l, ∀ p, (⟨b, p⟩ : (NodedSurface.sigma Z).S) ∈ G) (hG' : ∀ x ∉ IsCut.inner κ hκ, κ ⁻¹' 𝒟.disk x 1 ⊆ G)
    (hπ : ∀ b ∈ l, ∀ p, ∀ q ∈ G, π ⟨b, p⟩ = π q → q = ⟨b, p⟩) (hD : ∀ x, 𝔇.D x = π '' (κ ⁻¹' 𝒟.disk x 1)) (hh : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ 𝒟.disk x 1 → 𝔇.h x (π p) = h x (κ p)) :
    CylHyp univ 𝔇 ((nodalPairs X c).without (IsCut.inner κ hκ)) (𝒞.fam π) up ℓ l where
  level := ⟨fun x hx => H.up_partner x hx.2, fun x hx => H.lt x hx.2⟩
  nodup := H.nodup
  cyl b hb := H.isCyl hb (hG b hb) hG' (hπ b hb) hD hh
  mem₁ b hb := ⟨mem_univ _, H.notMem_inner hb (H.pt₁ b hb)⟩
  mem₂ b hb := ⟨mem_univ _, H.notMem_inner hb (H.pt₂ b hb)⟩
  not_up₁ := H.not_up₁
  up₂ := H.up₂
  le := H.le
  sub _ _ := subset_univ _
  disj b hb b' hb' hne := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hne (congrArg Sigma.fst (hπ b hb p _ (hG b' hb' q) hq.symm)).symm
  off b hb x hx h1 h2 := by
    rw [disjoint_left, hD]
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp⟩
    have h3 := hπ b hb p q (hG' x hx.2 hq) hp
    subst h3
    have h4 : 𝒟.cdisk x 1 ⊆ range (fun p => κ ⟨b, p⟩) :=
      (𝒟.isPreconnected_cdisk x).subset_isClopen (hκ.isEmb b).isClopen_range ⟨_, disk_subset_cdisk _ _ hq, ⟨p, rfl⟩⟩
    obtain ⟨p₀, hp₀⟩ := h4 (𝒟.self_mem_cdisk _ zero_le_one)
    exact (H.only b hb x p₀ hp₀).elim h1 h2

end CylPieces

/-! ## 3. The decomposition without the cylinders -/

/-- The coordinates `h_x` are holomorphic in a disc which does not depend on `w` near `w₀`. -/
theorem NodalDiscs.exists_holo {Y : NodalSurface 0} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : Set W} (A : NodalDiscs Y W Q) (hQ : IsOpen Q) {w₀ : W} (hw₀ : w₀ ∈ Q) :
    ∃ r₀ > 0, ∀ᶠ w in 𝓝 w₀, ∀ x z, ‖(A.Γ x).G (w, z)‖ < r₀ → DifferentiableAt ℂ (fun z => (A.Γ x).G (w, z)) z := by
  have key : ∀ x, ∃ r₀ > 0, ∀ᶠ w in 𝓝 w₀, ∀ z, ‖(A.Γ x).G (w, z)‖ < r₀ → DifferentiableAt ℂ (fun z => (A.Γ x).G (w, z)) z := fun x => by
    have h1 : Tendsto (fun y : W × ℂ => (y.1, (A.Γ' x).G y)) (𝓝 (w₀, 0)) (𝓝 (w₀, 0)) := by
      have := (continuousAt_fst (p := (w₀, (0 : ℂ)))).prodMk ((A.Γ' x).smooth w₀ hw₀ 0).continuousAt
      rw [ContinuousAt, (A.Γ' x).zero w₀ hw₀] at this
      exact this
    have h2 := h1.eventually ((A.Γ x).holo w₀ hw₀)
    rw [nhds_prod_eq] at h2
    obtain ⟨p1, hp1, p2, hp2, h3⟩ := eventually_prod_iff.1 h2
    obtain ⟨r₀, hr₀, h4⟩ := Metric.eventually_nhds_iff.1 hp2
    refine ⟨r₀, hr₀, ?_⟩
    filter_upwards [hp1, hQ.mem_nhds hw₀] with w h5 h6 z hz
    have h7 := h3 h5 (h4 (y := (A.Γ x).G (w, z)) (by rwa [dist_zero_right]))
    simpa only [A.left x w h6] using h7
  choose r₀ h1 h2 using key
  rcases isEmpty_or_nonempty (nodalPts Y) with he | he
  · exact ⟨1, one_pos, Eventually.of_forall fun _ x => he.elim x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min r₀
  exact ⟨r₀ x₀, h1 x₀, (eventually_all.2 h2).mono fun w h x z hz => h x z (hz.trans_le (hx₀ x))⟩

variable {κ : (NodedSurface.sigma Z).S → α.X.S}

/-- The coordinates on the glued surface are holomorphic. -/
theorem SplitGluing.holFun_coord {S : VaryGluing F B τ₀} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r : ℝ} {y : P × F.Param} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S}
    {hk : ∀ b, (𝒟' b).AgreesOn (k' b)} (A : SplitGluing S hκ 𝒟' r y a' k' hk) (hv : S.v y ∈ F.𝔡.V) (hk' : ∀ b p, Intertwines (k' b) (F.𝔡.j (S.v y)) (fun p => κ ⟨b, p⟩) p) {x : nodalPts α.X}
    (hx : x ∉ IsCut.inner κ hκ) (hd : ∀ z, ‖(B.Γ x).G (S.w y, z)‖ < r → DifferentiableAt ℂ (fun z => (B.Γ x).G (S.w y, z)) z) {ζ : (𝒟'.glued a' hk).S} (hζ : ζ ∈ A.𝔇.D x) (hr : ‖A.𝔇.h x ζ‖ < r) :
    HolFun (𝒟'.glued a' hk).j (A.𝔇.h x) ζ := by
  have hζ' := hζ
  rw [A.disc] at hζ'
  obtain ⟨p, hp, rfl⟩ := hζ'
  obtain ⟨hp1, hp2⟩ := A.coord x hx p hp
  have hp' : κ p ∈ F.𝒟.disk x 1 := hp
  rw [hp2] at hr
  -- the chart is holomorphic for `j(v')`
  have c1 : HolFun (F.𝔡.j (S.v y)) (F.𝒟.chart x) (κ p) := by
    have h1 := (F.𝒟.hol x).holo (κ p) hp'.1
    refine ⟨α.X.areaMD (F.𝒟.chart x) (κ p), (contMDiffAt_chart (𝒟 := F.𝒟) hp'.1).mdifferentiableAt (by simp) |>.hasMFDerivAt, fun v => ?_⟩
    rw [F.agrees _ hv x _ (disk_subset_cdisk _ _ hp')]
    exact h1 v
  have c2 : HolFun (F.𝔡.j (S.v y)) (B.coord F.𝒟 (S.w y) x) (κ p) := c1.comp (g := fun z => (B.Γ x).G (S.w y, z)) (hd _ hr)
  have c3 : HolFun (sigmaACS k') (fun q => B.coord F.𝒟 (S.w y) x (κ q)) p := by
    obtain ⟨T, h1, h2⟩ := c2
    obtain ⟨T', h3, h4⟩ : Intertwines (sigmaACS k') (F.𝔡.j (S.v y)) κ p := intertwines_sigma (b := p.1) (p := p.2) (hκ.emb.mdiff p) (hk' p.1 p.2)
    refine ⟨T.comp T', h1.comp p h3, fun v => ?_⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [h4, h2]
  obtain ⟨T, h1, h2⟩ := c3
  have h5 : (fun q => A.𝔇.h x (𝒟'.proj a' hk q)) =ᶠ[𝓝 p] fun q => B.coord F.𝒟 (S.w y) x (κ q) := by
    filter_upwards [((isOpen_disk (𝒟 := F.𝒟) x 1).preimage hκ.emb.continuous).mem_nhds hp] with q hq using (A.coord x hx q hq).2
  have h1' := h1.congr_of_eventuallyEq h5
  have h6 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A.𝔇.h x) (𝒟'.proj a' hk p) := (MultiDisks.mdifferentiableAt_iff_comp_proj hk hp1).2 h1'.mdifferentiableAt
  have h7 : ∀ v, T v = (show E2 →L[ℝ] ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A.𝔇.h x) (𝒟'.proj a' hk p)) (𝒟'.D a' hk p v) := fun v =>
    (congrArg (fun L : E2 →L[ℝ] ℂ => L v) h1'.mfderiv).symm.trans (MultiDisks.mfderiv_comp_proj hk hp1 h6 v)
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A.𝔇.h x) (𝒟'.proj a' hk p), h6.hasMFDerivAt, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := (MultiDisks.D_bijective hk hp1).2 v
  exact (congrArg _ (MultiDisks.D_J hk hp1 u).symm).trans ((h7 _).symm.trans ((h2 u).trans (congrArg _ (h7 u))))

/-- The inclusion of a piece is holomorphic. -/
theorem intertwines_sigmaMk (k' : ∀ b, AlmostComplexStructure E2 (Z b).S) (b : K) (p : (Z b).S) : Intertwines (k' b) (sigmaACS k') (fun p => (⟨b, p⟩ : (NodedSurface.sigma Z).S)) p := by
  obtain ⟨h1, h2⟩ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => (⟨b, p⟩ : (NodedSurface.sigma Z).S)) p ∧ True := ⟨(isEmb_sigmaMk (Z := Z) b).mdiff p, trivial⟩
  have h3 : ∀ v : E2, (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => (⟨b, p⟩ : (NodedSurface.sigma Z).S)) p) v = v := fun v =>
    congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_sigmaMk (M := fun c => (Z c).S) (J₀ := 𝓘(ℝ, E2)) b p)
  exact ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => (⟨b, p⟩ : (NodedSurface.sigma Z).S)) p, h1.hasMFDerivAt, fun v => (h3 _).trans (congrArg _ (h3 v).symm)⟩

/-- A piece on which nothing is glued is compact in the glued surface. -/
theorem isCompact_range_piece {𝒟' : MultiDisks Z} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) {b : K}
    (hd : ∀ p : (Z b).S, (⟨b, p⟩ : (NodedSurface.sigma Z).S) ∈ 𝒟'.dom a') : IsCompact (range fun p : (Z b).S => 𝒟'.proj a' hk ⟨b, p⟩) :=
  isCompact_range (continuous_iff_continuousAt.2 fun p => (MultiDisks.continuousAt_proj hk (hd p)).comp (f := fun p => (⟨b, p⟩ : (NodedSurface.sigma Z).S)) continuous_sigmaMk.continuousAt)

/-- **The decomposition of the member `α_{(a, v)}` without the trivial cylinders.** For small `r` and `y` near `(τ₀, 0)`: the pieces which are not in `l`, glued at the ends which are joined by chains of
cylinders, with the products of the constants. If no constant is `0`, the map is onto; in general its image is the image without the cylinders on which nothing is glued at both ends. -/
theorem VaryGluing.exists_split_drop (S : VaryGluing F B τ₀) (hO : IsOpen O) (hκ : IsCut α.X Z κ) (𝒟' : MultiDisks Z) : ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)),
    ∀ (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S) (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) (A : SplitGluing S hκ 𝒟' r y a' k' hk),
      (∀ b p, Intertwines (k' b) (F.𝔡.j (S.v y)) (fun p => κ ⟨b, p⟩) p) →
      ∀ (𝒞 : CylPieces α.X Z) (up : nodalPts α.X → Prop) (ℓ : nodalPts α.X → ℤ) (l : List K), 𝒞.IsCyls hκ F.𝒟 (B.coord F.𝒟 (S.w y)) k' up ℓ l →
      ∃ (Θ' : (𝒟'.glued a' hk).S → F.𝒟.Glued (F.c .exponential (S.o y))) (R' : Set (F.𝒟.Glued (F.c .exponential (S.o y)))),
        IsEndGluing r (univ \ ⋃ b ∈ l, range fun p : (Z b).S => 𝒟'.proj a' hk ⟨b, p⟩) A.𝔇 (𝒞.pairs l ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ))) Θ' R' ∧
        (∀ x ∈ (𝒞.pairs l ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ))).A, ∃ l', EndChain ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)) (𝒞.fam id) x
          ((𝒞.pairs l ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ))).σ x) ((𝒞.pairs l ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ))).c x) l') ∧
        ((∀ e, S.cst y e ≠ 0) → R' = univ) ∧
        (∀ ζ ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).dom A.𝔇 r univ, ζ ∉ ⋃ b ∈ l, range (fun p : (Z b).S => 𝒟'.proj a' hk ⟨b, p⟩) →
          ζ ∈ (𝒞.pairs l ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ))).dom A.𝔇 r (univ \ ⋃ b ∈ l, range fun p : (Z b).S => 𝒟'.proj a' hk ⟨b, p⟩) ∧ Θ' ζ = A.Θ ζ) ∧
        ∀ ζ ∈ (𝒞.pairs l ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ))).dom A.𝔇 r (univ \ ⋃ b ∈ l, range fun p : (Z b).S => 𝒟'.proj a' hk ⟨b, p⟩),
          Intertwines (𝒟'.glued a' hk).j (F.surf .exponential (S.o y)).X.j Θ' ζ := by
  obtain ⟨r₀, hr₀, h1⟩ := B.exists_holo hO S.mem.self_of_nhds.1
  have hw : ContinuousAt S.w (τ₀, 0) := continuousAt_fst.prodMk (contDiffAt_snd.comp _ S.smooth.self_of_nhds).continuousAt
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, fun r hr hr' => ?_⟩
  filter_upwards [hw.eventually h1, S.mem] with y hy hm a' k' hk A hk' 𝒞 up ℓ l H
  have hr1 : r ≤ 1 := hr'.trans (min_le_right _ _)
  -- nothing is glued on the cylinders
  have hd : ∀ b ∈ l, ∀ p : (Z b).S, (⟨b, p⟩ : (NodedSurface.sigma Z).S) ∈ 𝒟'.dom a' := fun b hb p x _ _ => by
    obtain ⟨e, he, -⟩ := x.2
    rw [H.nodes b hb] at he
    exact he
  have hπ : ∀ b ∈ l, ∀ p q, q ∈ 𝒟'.dom a' → 𝒟'.proj a' hk ⟨b, p⟩ = 𝒟'.proj a' hk q → q = ⟨b, p⟩ := fun b hb p q hq e => by
    rcases (MultiDisks.proj_eq_iff hk (hd b hb p) hq).1 e with h2 | ⟨b', x, p', q', h2, -⟩
    · exact h2.symm
    · obtain rfl : b = b' := congrArg Sigma.fst h2
      obtain ⟨e, he, -⟩ := x.2
      rw [H.nodes b hb] at he
      exact he.elim
  have hG' : ∀ x ∉ IsCut.inner κ hκ, κ ⁻¹' F.𝒟.disk x 1 ⊆ 𝒟'.dom a' := fun x hx p hp => (A.coord x hx p hp).1
  have hC := H.cylHyp (c := S.cst y) (π := 𝒟'.proj a' hk) (𝔇 := A.𝔇) hd hG' hπ A.disc fun x hx p hp => (A.coord x hx p hp).2
  -- the coordinates of the cylinders are holomorphic
  have hol : ∀ b ∈ l, ∀ (ψ : OpenPartialHomeomorph (Z b).S ℂ) (z : (Z b).S), (pieceJ Z b (k' b)).IsHolChart ψ z → ψ.target = univ → ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ ψ.symm → ∀ m : ℂ,
      ∀ Θ : (𝒟'.glued a' hk).S → F.𝒟.Glued (F.c .exponential (S.o y)), ∀ x ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).A, ∀ a : ℂ, ∀ ζ ∈ A.𝔇.D x, ‖A.𝔇.h x ζ‖ < r →
      Intertwines (𝒟'.glued a' hk).j (F.surf .exponential (S.o y)).X.j Θ (𝒟'.proj a' hk ⟨b, ψ.symm (m * (a * A.𝔇.h x ζ))⟩) →
      Intertwines (𝒟'.glued a' hk).j (F.surf .exponential (S.o y)).X.j (fun q => Θ (𝒟'.proj a' hk ⟨b, ψ.symm (m * (a * A.𝔇.h x q))⟩)) ζ := by
    intro b hb ψ z hψ ht hs m Θ x hx a ζ hζ hζr hΘ
    have c1 := A.holFun_coord hm.2 hk' hx.2 (fun z hz => hy x z (hz.trans_le (hr'.trans (min_le_left _ _)))) hζ hζr
    have c2 : HolFun (𝒟'.glued a' hk).j (fun q => m * (a * A.𝔇.h x q)) ζ := c1.comp (g := fun z => m * (a * z)) (by fun_prop)
    have c3 : Intertwines (𝒟'.glued a' hk).j (k' b) (fun q => ψ.symm (m * (a * A.𝔇.h x q))) ζ := c2.intertwines_symm hψ hs.contMDiffOn (by rw [ht]; exact mem_univ _)
    have c4 : Intertwines (k' b) (𝒟'.glued a' hk).j (fun p => 𝒟'.proj a' hk ⟨b, p⟩) (ψ.symm (m * (a * A.𝔇.h x ζ))) := by
      have c5 : Intertwines (k' b) (sigmaACS k') (fun p => (⟨b, p⟩ : (NodedSurface.sigma Z).S)) (ψ.symm (m * (a * A.𝔇.h x ζ))) := intertwines_sigmaMk k' b _
      exact (intertwines_proj_multi hk (hd b hb _)).comp c5
    have c6 : Intertwines (𝒟'.glued a' hk).j (𝒟'.glued a' hk).j (fun q => 𝒟'.proj a' hk ⟨b, ψ.symm (m * (a * A.𝔇.h x q))⟩) ζ :=
      Intertwines.comp (χ := fun p => 𝒟'.proj a' hk ⟨b, p⟩) (θ := fun q => ψ.symm (m * (a * A.𝔇.h x q))) c4 c3
    exact Intertwines.comp (θ := fun q => 𝒟'.proj a' hk ⟨b, ψ.symm (m * (a * A.𝔇.h x q))⟩) hΘ c6
  obtain ⟨Θ', R', a1, a2, -, a4, a5, a6⟩ := hC.exists_dropAll hr hr1 (fun Θ ζ => Intertwines (𝒟'.glued a' hk).j (F.surf .exponential (S.o y)).X.j Θ ζ) (fun Θ Θ' p e h => h.congr e) l A.gluing isOpen_univ
    (fun b hb => (isCompact_range_piece hk (hd b hb)).isClosed) A.top (fun b hb => hol b hb (𝒞.φ b) _ (H.coord b hb).pos (H.coord b hb).target (H.smooth₁ b hb) _)
    (fun b hb => hol b hb (𝒞.φ' b) _ (H.coord b hb).neg (H.coord b hb).target' (H.smooth₂ b hb) _) A.hol
  rw [𝒞.dropAll_eq] at a1 a2 a5 a6
  refine ⟨Θ', R', a1, fun x hx => ?_, fun hc => a4 fun x _ => hc _, a5, a6⟩
  obtain ⟨l', h2⟩ := a2 x hx
  exact ⟨l', 𝒞.chain_eq _ h2⟩

end SFT
