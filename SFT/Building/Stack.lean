import SFT.Building.Pieces
import SFT.Building.BuildingTower

/-!
# Stacking of stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4: if the positive punctures of `α` and the negative punctures of `β` are matched, with the same periodic
orbits, then `β` can be put on top of `α`; `(α₀, b̂₁, …, α_d)` and `(β₀, b̂₁', …, β_e)` give `(α₀, b̂₁, …, α_d, b̂, β₀, b̂₁', …, β_e)`.

* `NodedSurface.disj 𝒴 N`: the disjoint union of a finite family of noded surfaces, with additional nodal pairs `N`; `isEmb_mk`, `isEmb_desc`.
* **`Building.Matching α β`**: a bijection `e` from the positive free punctures of `α` to the negative ones of `β` with equal orbits, and at every pair `(z, e z)` an angle along which the two maps have equal limits.
  **`Building.exists_matching`**: every bijection which respects the orbits comes from a matching.
* **`Building.stack`**: the stacked building; `top_stack`: `d = d(α) + d(β) + 1`.
* `Matching.agree_low`, `Matching.agree_upp`; **`lowerStackIso`**, **`upperStackIso`**: the lower and the upper part of `stack α β` are `α` and `β`.

The labels of the punctures play no role: a matching is a bijection of the sets of punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Disjoint unions of noded surfaces -/

namespace NodedSurface

section Disj

variable {I : Type} [Finite I] (𝒴 : I → NodedSurface)

/-- The nodal pairs of the summands. -/
def innerNodes : Set (Sym2 (Σ i, (𝒴 i).S)) := {p | ∃ i, ∃ q ∈ (𝒴 i).nodes, p = q.map (Sigma.mk i)}

/-- **The disjoint union with additional nodal pairs `N`.** -/
def disj (N : Set (Sym2 (Σ i, (𝒴 i).S))) (hN : N.Finite) (hd : ∀ p ∈ N, ¬ p.IsDiag) (h1 : ∀ p ∈ N, ∀ q ∈ N, ∀ x, x ∈ p → x ∈ q → p = q)
    (h2 : ∀ p ∈ N, ∀ i, ∀ y ∈ (𝒴 i).nodalPts, (⟨i, y⟩ : Σ i, (𝒴 i).S) ∉ p) : NodedSurface where
  S := Σ i, (𝒴 i).S
  j := sigmaACS fun i => (𝒴 i).j
  nodes := innerNodes 𝒴 ∪ N
  finite_nodes := by
    refine Set.Finite.union ?_ hN
    refine (finite_iUnion fun i => (𝒴 i).finite_nodes.image (Sym2.map (Sigma.mk (β := fun i => (𝒴 i).S) i))).subset ?_
    rintro p ⟨i, q, hq, rfl⟩
    exact mem_iUnion.2 ⟨i, q, hq, rfl⟩
  not_diag := by
    rintro _ (⟨i, q, hq, rfl⟩ | hp)
    · exact fun h => (𝒴 i).not_diag q hq ((Sym2.isDiag_map (sigma_mk_injective (β := fun c => (𝒴 c).S))).1 h)
    · exact hd _ hp
  disjoint := by
    have key : ∀ p ∈ innerNodes 𝒴, ∀ q ∈ N, ∀ x, x ∈ p → x ∉ q := by
      rintro _ ⟨i, q, hq, rfl⟩ p hp x hx
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
      exact h2 p hp i y ⟨q, hq, hy⟩
    rintro p (hp | hp) q (hq | hq) x hx hx'
    · obtain ⟨c, q₁, hq₁, rfl⟩ := hp
      obtain ⟨c', q₂, hq₂, rfl⟩ := hq
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 hx'
      obtain rfl : c' = c := congrArg Sigma.fst hab
      rw [sigma_mk_injective hab] at hb
      rw [(𝒴 c').disjoint q₁ hq₁ q₂ hq₂ a ha hb]
    · exact absurd hx' (key p hp q hq x hx)
    · exact absurd hx (key q hq p hp x hx')
    · exact h1 p hp q hq x hx hx'

variable {𝒴} {N : Set (Sym2 (Σ i, (𝒴 i).S))} {hN : N.Finite} {hd : ∀ p ∈ N, ¬ p.IsDiag} {h1 : ∀ p ∈ N, ∀ q ∈ N, ∀ x, x ∈ p → x ∈ q → p = q}
  {h2 : ∀ p ∈ N, ∀ i, ∀ y ∈ (𝒴 i).nodalPts, (⟨i, y⟩ : Σ i, (𝒴 i).S) ∉ p}

/-- The inclusion of a summand. -/
def inj (i : I) (y : (𝒴 i).S) : (disj 𝒴 N hN hd h1 h2).S := (⟨i, y⟩ : Σ i, (𝒴 i).S)

theorem tm_inj (i : I) (y : (𝒴 i).S) : tm (𝒴 i) (disj 𝒴 N hN hd h1 h2) (inj i) y = ContinuousLinearMap.id ℝ E2 :=
  mfderiv_sigmaMk (M := fun i => (𝒴 i).S) (J₀ := 𝓘(ℝ, E2)) i y

theorem isEmb_inj (i : I) : IsEmb (Y := 𝒴 i) (X := disj 𝒴 N hN hd h1 h2) (inj i) where
  emb := IsOpenEmbedding.sigmaMk (σ := fun i => (𝒴 i).S) (i := i)
  smooth := contMDiff_sigmaMk (M := fun i => (𝒴 i).S) i
  inv y := by
    classical
    let g : (Σ i, (𝒴 i).S) → (𝒴 i).S := fun x => if hx : x.1 = i then hx ▸ x.2 else y
    have hg : ∀ z, g ⟨i, z⟩ = z := fun z => dif_pos rfl
    refine ⟨g, hg, (contMDiffAt_sigma_iff (M := fun i => (𝒴 i).S)).2 ?_⟩
    rw [show g ∘ Sigma.mk i = id from funext hg]
    exact contMDiffAt_id
  holo y v := by
    rw [tm_inj]; rfl

/-- **Embeddings of the summands with disjoint images give an embedding of the disjoint union.** -/
theorem isEmb_desc {X : NodedSurface} {κ : ∀ i, (𝒴 i).S → X.S} (h : ∀ i, IsEmb (Y := 𝒴 i) (X := X) (κ i)) (hκ : ∀ i j y y', κ i y = κ j y' → i = j) :
    IsEmb (Y := disj 𝒴 N hN hd h1 h2) (X := X) (fun x : Σ i, (𝒴 i).S => κ x.1 x.2) := by
  have hinj : Injective (fun x : Σ i, (𝒴 i).S => κ x.1 x.2) := by
    rintro ⟨i, y⟩ ⟨j, y'⟩ hxy
    obtain rfl := hκ i j y y' hxy
    exact congrArg (Sigma.mk i) ((h i).injective hxy)
  have htm : ∀ i y, tm (disj 𝒴 N hN hd h1 h2) X (fun x : Σ i, (𝒴 i).S => κ x.1 x.2) (⟨i, y⟩ : Σ i, (𝒴 i).S) = tm (𝒴 i) X (κ i) y := fun i y =>
    mfderiv_sigma (M := fun i => (𝒴 i).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) (fun x : Σ i, (𝒴 i).S => κ x.1 x.2) i y
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_sigma fun i => (h i).continuous) hinj (isOpenMap_sigma.2 fun i => (h i).emb.isOpenMap),
    contMDiff_sigma_iff.2 fun i => (h i).smooth, ?_, ?_⟩
  · rintro ⟨i, y⟩
    classical
    obtain ⟨g, hg, hg1⟩ := (h i).inv y
    let G : X.S → Σ i, (𝒴 i).S := fun x => if hx : ∃ z : Σ i, (𝒴 i).S, κ z.1 z.2 = x then hx.choose else ⟨i, y⟩
    have hG : ∀ z : Σ i, (𝒴 i).S, G (κ z.1 z.2) = z := fun z => by
      have hx : ∃ z' : Σ i, (𝒴 i).S, κ z'.1 z'.2 = κ z.1 z.2 := ⟨z, rfl⟩
      exact (dif_pos hx).trans (hinj hx.choose_spec)
    refine ⟨G, hG, ?_⟩
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => (⟨i, g x⟩ : Σ i, (𝒴 i).S)) (κ i y) :=
      ContMDiffAt.comp (κ i y) (contMDiff_sigmaMk (M := fun i => (𝒴 i).S) i _) hg1
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(h i).emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with x hx
    obtain ⟨x, rfl⟩ := hx
    rw [hg]; exact hG ⟨i, x⟩
  · rintro ⟨i, y⟩ v
    rw [htm]
    exact (h i).holo y v

end Disj

/-- The class of `(v, w)` under `(v, w) ~ (r θ∗v, r' (-θ)∗w)` for tangent vectors of two surfaces. -/
def crossAngle (X Y : NodedSurface) (x : X.S) (y : Y.S) (v w : E2) : Set (E2 × E2) :=
  {z | ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧ ∃ θ : ℝ, z = (r • X.rot x θ v, r' • Y.rot y (-θ) w)}

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

/-! ## 2. Matchings -/

/-- **A matching** of the positive free punctures of `α` and the negative free punctures of `β`, with an angle at every pair. -/
structure Matching (α β : Building H k δ) where
  e : α.data.pos ≃ β.data.neg
  orbit : ∀ z, α.data.orbit z.1 = β.data.orbit (e z).1
  angle : α.data.pos → Set (E2 × E2)
  isAngle : ∀ z, ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ angle z = NodedSurface.crossAngle α.dom β.dom z.1 (e z).1 v w
  lim : ∀ z, ∀ v ∈ angle z, ∃ q, α.dom.IsDirLimit α.data.u z.1 v.1 q ∧ β.dom.IsDirLimit β.data.u (e z).1 v.2 q

variable {α β : Building H k δ}

variable (α β) in
/-- The two surfaces, `α` below. -/
def two : Bool → NodedSurface
  | false => α.dom
  | true => β.dom

/-- A function on the disjoint union. -/
def glueFun {T : Type*} (f : α.dom.S → T) (g : β.dom.S → T) : (Σ b, (two α β b).S) → T
  | ⟨false, y⟩ => f y
  | ⟨true, y⟩ => g y

namespace Matching

variable (M : Matching α β)

/-- The new interface pairs. -/
def pairs : Set (Sym2 (Σ b, (two α β b).S)) := range fun z : α.data.pos => s(⟨false, z.1⟩, ⟨true, (M.e z).1⟩)

/-- **The domain of the stacked building.** -/
def dom : NodedSurface :=
  NodedSurface.disj (two α β) M.pairs
    (by
      have : Finite α.data.pos := α.isBuilding.finite_pos
      exact finite_range _)
    (by
      rintro _ ⟨z, rfl⟩ h
      exact Bool.false_ne_true (congrArg Sigma.fst (Sym2.mk_isDiag_iff.1 h)))
    (by
      rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ x hx hx'
      have key : z = z' := by
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hx' with h | h
        · exact Subtype.ext (sigma_mk_injective (β := fun b => (two α β b).S) h)
        · exact absurd (congrArg Sigma.fst h) Bool.false_ne_true
        · exact absurd (congrArg Sigma.fst h).symm Bool.false_ne_true
        · exact M.e.injective (Subtype.ext (sigma_mk_injective (β := fun b => (two α β b).S) h))
      rw [key])
    (by
      rintro _ ⟨z, rfl⟩ (_ | _) y hy h
      · rcases Sym2.mem_iff.1 h with h | h
        · obtain rfl := sigma_mk_injective (β := fun b => (two α β b).S) h
          exact disjoint_left.1 α.isBuilding.free_nodal (Or.inr z.2) hy
        · exact absurd (congrArg Sigma.fst h) Bool.false_ne_true
      · rcases Sym2.mem_iff.1 h with h | h
        · exact absurd (congrArg Sigma.fst h).symm Bool.false_ne_true
        · obtain rfl := sigma_mk_injective (β := fun b => (two α β b).S) h
          exact disjoint_left.1 β.isBuilding.free_nodal (Or.inl (Or.inl (M.e z).2)) hy)

/-- The inclusion of the lower building. -/
def low (y : α.dom.S) : M.dom.S := (⟨false, y⟩ : Σ b, (two α β b).S)

/-- The inclusion of the upper building. -/
def upp (y : β.dom.S) : M.dom.S := (⟨true, y⟩ : Σ b, (two α β b).S)

theorem cases (x : M.dom.S) : (∃ y, x = M.low y) ∨ ∃ y, x = M.upp y := by
  obtain ⟨(_ | _), y⟩ := x
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem low_injective : Injective M.low := fun _ _ h => sigma_mk_injective (β := fun b => (two α β b).S) (i := false) h

theorem upp_injective : Injective M.upp := fun _ _ h => sigma_mk_injective (β := fun b => (two α β b).S) (i := true) h

theorem low_ne_upp (y : α.dom.S) (y' : β.dom.S) : M.low y ≠ M.upp y' := fun h =>
  Bool.false_ne_true (congrArg (fun x : Σ b, (two α β b).S => x.1) h)

theorem isEmb_low : NodedSurface.IsEmb (X := M.dom) (Y := α.dom) M.low := NodedSurface.isEmb_inj (𝒴 := two α β) false

theorem isEmb_upp : NodedSurface.IsEmb (X := M.dom) (Y := β.dom) M.upp := NodedSurface.isEmb_inj (𝒴 := two α β) true

/-- Embeddings of the two surfaces with disjoint images. -/
theorem isEmb_glue {X : NodedSurface} {f : α.dom.S → X.S} {g : β.dom.S → X.S} (hf : NodedSurface.IsEmb (X := X) (Y := α.dom) f) (hg : NodedSurface.IsEmb (X := X) (Y := β.dom) g)
    (hne : ∀ y y', f y ≠ g y') : NodedSurface.IsEmb (X := X) (Y := M.dom) (glueFun (α := α) (β := β) f g) := by
  let κ : ∀ b, (two α β b).S → X.S := fun b => match b with | false => f | true => g
  have h1 : ∀ b, NodedSurface.IsEmb (X := X) (Y := two α β b) (κ b) := fun b => by
    cases b
    · exact hf
    · exact hg
  have h2 : NodedSurface.IsEmb (X := X) (Y := M.dom) (fun x : Σ b, (two α β b).S => κ x.1 x.2) := NodedSurface.isEmb_desc h1 fun i j y y' h => by
    cases i <;> cases j
    · rfl
    · exact absurd h (hne _ _)
    · exact absurd h.symm (hne _ _)
    · rfl
  have h3 : glueFun (α := α) (β := β) f g = fun x : Σ b, (two α β b).S => κ x.1 x.2 := by
    funext x
    obtain ⟨_ | _, y⟩ := x <;> rfl
  rw [h3]; exact h2

theorem tm_low (y : α.dom.S) : tm α.dom M.dom M.low y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := two α β) false y

theorem tm_upp (y : β.dom.S) : tm β.dom M.dom M.upp y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := two α β) true y

theorem mem_nodes {x x' : M.dom.S} : s(x, x') ∈ M.dom.nodes ↔ (∃ y y', s(y, y') ∈ α.dom.nodes ∧ x = M.low y ∧ x' = M.low y') ∨
    (∃ y y', s(y, y') ∈ β.dom.nodes ∧ x = M.upp y ∧ x' = M.upp y') ∨ (∃ z, x = M.low z.1 ∧ x' = M.upp (M.e z).1) ∨ ∃ z, x' = M.low z.1 ∧ x = M.upp (M.e z).1 := by
  constructor
  · rintro (⟨(_ | _), q, hq, h⟩ | ⟨z, h⟩)
    · induction q using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨a, b, hq, rfl, rfl⟩
        · exact Or.inl ⟨b, a, Eq.mp (congrArg (· ∈ (two α β _).nodes) Sym2.eq_swap) hq, rfl, rfl⟩
    · induction q using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨a, b, hq, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨b, a, Eq.mp (congrArg (· ∈ (two α β _).nodes) Sym2.eq_swap) hq, rfl, rfl⟩)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨z, rfl, rfl⟩))
  · rintro (⟨y, y', h, rfl, rfl⟩ | ⟨y, y', h, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
    · exact Or.inl ⟨false, _, h, rfl⟩
    · exact Or.inl ⟨true, _, h, rfl⟩
    · exact Or.inr ⟨z, rfl⟩
    · exact Or.inr ⟨z, Sym2.eq_swap⟩

theorem mem_nodes_low {y y' : α.dom.S} : s(M.low y, M.low y') ∈ M.dom.nodes ↔ s(y, y') ∈ α.dom.nodes := by
  rw [mem_nodes]
  constructor
  · rintro (⟨a, b, h, h1, h2⟩ | ⟨a, b, h, h1, h2⟩ | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
    · rwa [M.low_injective h1, M.low_injective h2]
    · exact absurd h1 (M.low_ne_upp _ _)
    · exact absurd h2 (M.low_ne_upp _ _)
    · exact absurd h2 (M.low_ne_upp _ _)
  · exact fun h => Or.inl ⟨y, y', h, rfl, rfl⟩

theorem mem_nodes_upp {y y' : β.dom.S} : s(M.upp y, M.upp y') ∈ M.dom.nodes ↔ s(y, y') ∈ β.dom.nodes := by
  rw [mem_nodes]
  constructor
  · rintro (⟨a, b, h, h1, h2⟩ | ⟨a, b, h, h1, h2⟩ | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
    · exact absurd h1.symm (M.low_ne_upp _ _)
    · rwa [M.upp_injective h1, M.upp_injective h2]
    · exact absurd h1.symm (M.low_ne_upp _ _)
    · exact absurd h1.symm (M.low_ne_upp _ _)
  · exact fun h => Or.inr (Or.inl ⟨y, y', h, rfl, rfl⟩)

theorem mem_nodes_cross {y : α.dom.S} {y' : β.dom.S} : s(M.low y, M.upp y') ∈ M.dom.nodes ↔ ∃ z : α.data.pos, y = z.1 ∧ y' = (M.e z).1 := by
  rw [mem_nodes]
  constructor
  · rintro (⟨a, b, h, h1, h2⟩ | ⟨a, b, h, h1, h2⟩ | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
    · exact absurd h2.symm (M.low_ne_upp _ _)
    · exact absurd h1 (M.low_ne_upp _ _)
    · exact ⟨z, M.low_injective h1, M.upp_injective h2⟩
    · exact absurd h2 (M.low_ne_upp _ _)
  · rintro ⟨z, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩))

/-! ## 3. The stacked building -/

/-- **The data of the stacked building.** The floors of `β` lie above those of `α`. -/
def data : BuildingData H M.dom where
  neg := {x | glueFun (α := α) (β := β) (· ∈ α.data.neg) (fun _ => False) x}
  mark := {x | glueFun (α := α) (β := β) (· ∈ α.data.mark) (· ∈ β.data.mark) x}
  pos := {x | glueFun (α := α) (β := β) (fun _ => False) (· ∈ β.data.pos) x}
  top := α.data.top + β.data.top + 1
  floor := glueFun (α := α) (β := β) α.data.floor fun y => β.data.floor y + (α.data.top + 1)
  orbit := glueFun (α := α) (β := β) α.data.orbit β.data.orbit
  a := glueFun (α := α) (β := β) α.data.a β.data.a
  u := glueFun (α := α) (β := β) α.data.u β.data.u
  angle := glueFun (α := α) (β := β) (fun y => glueFun (α := α) (β := β) (α.data.angle y) fun y' => {v | ∃ z : α.data.pos, y = z.1 ∧ y' = (M.e z).1 ∧ v ∈ M.angle z})
    fun y => glueFun (α := α) (β := β) (fun _ => ∅) (β.data.angle y)

theorem floor_low (y : α.dom.S) : M.data.floor (M.low y) = α.data.floor y := rfl

theorem floor_upp (y : β.dom.S) : M.data.floor (M.upp y) = β.data.floor y + (α.data.top + 1) := rfl

theorem isIface_low (y y' : α.dom.S) : M.data.IsIface (M.low y) (M.low y') ↔ α.data.IsIface y y' := and_congr_left fun _ => M.mem_nodes_low

theorem isIface_upp (y y' : β.dom.S) : M.data.IsIface (M.upp y) (M.upp y') ↔ β.data.IsIface y y' := by
  rw [BuildingData.IsIface, BuildingData.IsIface, M.mem_nodes_upp, floor_upp, floor_upp]
  exact and_congr_right fun _ => by omega

theorem isIface_cross (y : α.dom.S) (y' : β.dom.S) : M.data.IsIface (M.low y) (M.upp y') ↔ ∃ z : α.data.pos, y = z.1 ∧ y' = (M.e z).1 := by
  rw [BuildingData.IsIface, M.mem_nodes_cross, floor_upp, floor_low, and_iff_left_iff_imp]
  rintro ⟨z, rfl, rfl⟩
  rw [α.isBuilding.floor_pos _ z.2, β.isBuilding.floor_neg _ (M.e z).2]; omega

theorem not_isIface (y : α.dom.S) (y' : β.dom.S) : ¬ M.data.IsIface (M.upp y') (M.low y) := fun h => by
  have h1 := h.2
  rw [floor_upp, floor_low] at h1
  have := α.isBuilding.floor_le y; omega

theorem not_isNode (y : α.dom.S) (y' : β.dom.S) : M.data.floor (M.low y) ≠ M.data.floor (M.upp y') := fun h => by
  rw [floor_upp, floor_low] at h
  have := α.isBuilding.floor_le y; omega

/-- **The lower building is a part of the stacked building.** -/
theorem agree_low : BuildingData.Agree M.low α.data M.data 0 where
  emb := M.isEmb_low
  floor _ := rfl
  nodes _ _ := M.mem_nodes_low
  node_mem y x h := by
    rcases M.cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact ⟨y', rfl⟩
    · exact absurd h.2 (M.not_isNode _ _)
  mark _ := Iff.rfl
  pos y := by
    constructor
    · rintro (h | ⟨x, hx⟩)
      · exact h.elim
      · rcases M.cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
        · exact Or.inr ⟨y', (M.isIface_low _ _).1 hx⟩
        · obtain ⟨z, rfl, -⟩ := (M.isIface_cross _ _).1 hx
          exact Or.inl z.2
    · rintro (h | ⟨y', hy⟩)
      · exact Or.inr ⟨M.upp (M.e ⟨y, h⟩).1, (M.isIface_cross _ _).2 ⟨⟨y, h⟩, rfl, rfl⟩⟩
      · exact Or.inr ⟨_, (M.isIface_low _ _).2 hy⟩
  neg y := by
    refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨_, (M.isIface_low _ _).2 hy⟩⟩
    rcases M.cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact ⟨y', (M.isIface_low _ _).1 hx⟩
    · exact absurd hx (M.not_isIface _ _)
  orbit _ := rfl
  a _ := rfl
  u _ := rfl
  angle y y' := by rw [M.tm_low, M.tm_low]; rfl

/-- **The upper building is a part of the stacked building.** -/
theorem agree_upp : BuildingData.Agree M.upp β.data M.data (α.data.top + 1) where
  emb := M.isEmb_upp
  floor _ := rfl
  nodes _ _ := M.mem_nodes_upp
  node_mem y x h := by
    rcases M.cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd h.2.symm (M.not_isNode _ _)
    · exact ⟨y', rfl⟩
  mark _ := Iff.rfl
  pos y := by
    refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨_, (M.isIface_upp _ _).2 hy⟩⟩
    rcases M.cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd hx (M.not_isIface _ _)
    · exact ⟨y', (M.isIface_upp _ _).1 hx⟩
  neg y := by
    constructor
    · rintro (h | ⟨x, hx⟩)
      · exact h.elim
      · rcases M.cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨z, -, rfl⟩ := (M.isIface_cross _ _).1 hx
          exact Or.inl (M.e z).2
        · exact Or.inr ⟨y', (M.isIface_upp _ _).1 hx⟩
    · rintro (h | ⟨y', hy⟩)
      · obtain ⟨z, hz⟩ := M.e.surjective ⟨y, h⟩
        exact Or.inr ⟨M.low z.1, (M.isIface_cross _ _).2 ⟨z, rfl, by rw [hz]⟩⟩
      · exact Or.inr ⟨_, (M.isIface_upp _ _).2 hy⟩
  orbit _ := rfl
  a _ := rfl
  u _ := rfl
  angle y y' := by rw [M.tm_upp, M.tm_upp]; rfl

theorem floor_node (x y : M.dom.S) (h : s(x, y) ∈ M.dom.nodes) : M.data.floor x = M.data.floor y ∨ M.data.IsIface x y ∨ M.data.IsIface y x := by
  rcases M.mem_nodes.1 h with ⟨y, y', h1, rfl, rfl⟩ | ⟨y, y', h1, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · rw [isIface_low, isIface_low]; exact α.isBuilding.floor_node _ _ h1
  · rw [isIface_upp, isIface_upp, floor_upp, floor_upp]; exact (β.isBuilding.floor_node _ _ h1).imp_left fun h => by rw [h]
  · exact Or.inr (Or.inl ((M.isIface_cross _ _).2 ⟨z, rfl, rfl⟩))
  · exact Or.inr (Or.inr ((M.isIface_cross _ _).2 ⟨z, rfl, rfl⟩))

/-- The two parts. -/
private theorem isBuilding_aux [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (C : ∀ b, BuildingData H (two α β b)) (ι : ∀ b, (two α β b).S → M.dom.S) (s : Bool → ℕ)
    (h : ∀ b, BuildingData.Agree (ι b) (C b) M.data (s b)) (hC : ∀ b, (C b).IsBuilding k δ) (h0 : ι false = M.low) (h1 : ι true = M.upp) :
    M.data.IsBuilding k δ := by
  refine BuildingData.IsBuilding.of_cover h hC (fun x => ?_) hk hδ ?_ (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) M.floor_node (fun x x' hx => ?_) (fun x x' hx hr => ?_) fun i hi => ?_
  · rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨false, y, congrFun h0 y⟩
    · exact ⟨true, y, congrFun h1 y⟩
  · refine disjoint_left.2 fun x hx ⟨p, hp, hxp⟩ => ?_
    obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.1 hxp
    rcases M.mem_nodes.1 hp with ⟨y, y', h1, rfl, rfl⟩ | ⟨y, y', h1, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · refine (show y ∈ _ → y ∉ _ from fun h => disjoint_left.1 α.isBuilding.free_nodal h) ?_ ⟨_, h1, Sym2.mem_mk_left _ _⟩
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact hx.elim
    · refine (show y ∈ _ → y ∉ _ from fun h => disjoint_left.1 β.isBuilding.free_nodal h) ?_ ⟨_, h1, Sym2.mem_mk_left _ _⟩
      rcases hx with (hx | hx) | hx
      · exact hx.elim
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · rcases hx with (hx | hx) | hx
      · exact disjoint_left.1 α.isBuilding.neg_pos hx z.2
      · exact disjoint_left.1 α.isBuilding.mark_pos hx z.2
      · exact hx.elim
    · rcases hx with (hx | hx) | hx
      · exact hx.elim
      · exact disjoint_left.1 β.isBuilding.neg_mark (M.e z).2 hx
      · exact disjoint_left.1 β.isBuilding.neg_pos (M.e z).2 hx
  · rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (α.isBuilding.floor_le y).trans (by change _ ≤ _ + _ + 1; omega)
    · have := β.isBuilding.floor_le y
      change _ + (_ + 1) ≤ _ + _ + 1; omega
  · rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact α.isBuilding.floor_neg y hx
    · exact hx.elim
  · rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact hx.elim
    · have := β.isBuilding.floor_pos y hx
      change _ + (_ + 1) = _ + _ + 1; omega
  · rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases M.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · rw [isIface_low] at hx; exact α.isBuilding.angle_empty y y' hx
    · rw [isIface_cross] at hx
      exact eq_empty_of_forall_notMem fun v ⟨z, h1, h2, _⟩ => hx ⟨z, h1, h2⟩
    · rfl
    · rw [isIface_upp] at hx; exact β.isBuilding.angle_empty y y' hx
  · rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases M.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd ⟨y', congrFun h0 y'⟩ (hr false ⟨y, congrFun h0 y⟩)
    · obtain ⟨z, rfl, rfl⟩ := (M.isIface_cross _ _).1 hx
      have ha : M.data.angle (M.low z.1) (M.upp (M.e z).1) = M.angle z := by
        ext v
        refine ⟨fun ⟨z', h1, _, h2⟩ => ?_, fun h => ⟨z, rfl, rfl, h⟩⟩
        rwa [Subtype.ext h1]
      rw [ha]
      refine ⟨M.orbit z, ?_, fun v hv => ?_⟩
      · obtain ⟨v, w, hv, hw, h2⟩ := M.isAngle z
        exact ⟨v, w, hv, hw, h2⟩
      · obtain ⟨q, h2, h3⟩ := M.lim z v hv
        refine ⟨q, ?_, ?_⟩
        · have h4 := (M.agree_low.isDirLimit_iff (y := z.1)).1 h2
          rwa [M.tm_low] at h4
        · have h4 := (M.agree_upp.isDirLimit_iff (y := (M.e z).1)).1 h3
          rwa [M.tm_upp] at h4
    · exact absurd hx (M.not_isIface _ _)
    · exact absurd ⟨y', congrFun h1 y'⟩ (hr true ⟨y, congrFun h1 y⟩)
  · by_cases h2 : i ≤ α.data.top
    · obtain ⟨y, hy, h3⟩ := α.isBuilding.nontrivial i h2
      exact ⟨M.low y, hy, fun h4 => h3 ((M.agree_low.isTrivialCyl_iff M.floor_node y).2 h4)⟩
    · obtain ⟨y, hy, h3⟩ := β.isBuilding.nontrivial (i - (α.data.top + 1)) (by change i ≤ _ + _ + 1 at hi; omega)
      exact ⟨M.upp y, by rw [floor_upp]; omega, fun h4 => h3 ((M.agree_upp.isTrivialCyl_iff M.floor_node y).2 h4)⟩

end Matching

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- **The stacked building**: `β` on top of `α`. -/
def stack (M : Matching α β) : Building H k δ where
  dom := M.dom
  data := M.data
  isBuilding := M.isBuilding_aux hk hδ (fun b => match b with | false => α.data | true => β.data) (fun b => match b with | false => M.low | true => M.upp)
    (fun b => match b with | false => 0 | true => α.data.top + 1) (fun b => match b with | false => M.agree_low | true => M.agree_upp)
    (fun b => match b with | false => α.isBuilding | true => β.isBuilding) rfl rfl

/-- **The number of interfaces**: `d = d(α) + d(β) + 1`. -/
theorem top_stack (M : Matching α β) : (stack hk hδ M).data.top = α.data.top + β.data.top + 1 := rfl

/-! ## 4. The lower and the upper part of a stacked building -/

/-- The stacked building with its new interface. -/
def stackObj (M : Matching α β) : WithIface H k δ α.data.top := ⟨stack hk hδ M, by change _ < _ + _ + 1; omega⟩

/-- **The lower part of `stack α β` is `α`.** -/
def lowerStackIso (M : Matching α β) : Iso ((lowerFunctor hk hδ α.data.top).obj (stackObj hk hδ M)) α :=
  isoOfAgree (β₁ := stack hk hδ M) (β₂ := stack hk hδ M) (((lowerPart α.data.top).obj (stackObj hk hδ M)).agree hk hδ) M.agree_low (Iso.refl _) (by
    refine Eq.trans ?_ (Eq.trans (((lowerPart α.data.top).obj (stackObj hk hδ M)).range_incl hk hδ) ?_)
    · rw [image_univ]; rfl
    · ext x
      rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact iff_of_true (α.isBuilding.floor_le y) ⟨y, rfl⟩
      · refine iff_of_false (fun h => ?_) fun ⟨y', h⟩ => M.low_ne_upp _ _ h
        change β.data.floor y + (α.data.top + 1) ≤ α.data.top at h; omega)

/-- **The upper part of `stack α β` is `β`.** -/
def upperStackIso (M : Matching α β) : Iso ((upperFunctor hk hδ α.data.top).obj (stackObj hk hδ M)) β :=
  isoOfAgree (β₁ := stack hk hδ M) (β₂ := stack hk hδ M) (((upperPart α.data.top).obj (stackObj hk hδ M)).agree hk hδ) M.agree_upp (Iso.refl _) (by
    refine Eq.trans ?_ (Eq.trans (((upperPart α.data.top).obj (stackObj hk hδ M)).range_incl hk hδ) ?_)
    · rw [image_univ]; rfl
    · ext x
      rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact iff_of_false (fun h => absurd (α.isBuilding.floor_le y) (not_le.2 h)) fun ⟨y', h⟩ => M.low_ne_upp _ _ h.symm
      · refine iff_of_true ?_ ⟨y, rfl⟩
        change α.data.top < β.data.floor y + (α.data.top + 1); omega)

/-! ## 5. Matchings exist -/

include hk hδ in
/-- **Every bijection of the punctures which respects the periodic orbits comes from a matching.** -/
theorem exists_matching (hδ' : ∀ o, δ o < 2 * Real.pi) (e : α.data.pos ≃ β.data.neg) (he : ∀ z, α.data.orbit z.1 = β.data.orbit (e z).1) :
    ∃ M : Matching α β, M.e = e := by
  -- the disjoint union without additional pairs
  let X : NodedSurface := NodedSurface.disj (two α β) ∅ finite_empty (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
  let ι : α.dom.S → X.S := NodedSurface.inj (𝒴 := two α β) false
  let κ : β.dom.S → X.S := NodedSurface.inj (𝒴 := two α β) true
  have hι : NodedSurface.IsEmb (X := X) (Y := α.dom) ι := NodedSurface.isEmb_inj (𝒴 := two α β) false
  have hκ : NodedSurface.IsEmb (X := X) (Y := β.dom) κ := NodedSurface.isEmb_inj (𝒴 := two α β) true
  have tι : ∀ y, tm α.dom X ι y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := two α β) false
  have tκ : ∀ y, tm β.dom X κ y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := two α β) true
  let a : X.S → ℝ := glueFun (α := α) (β := β) α.data.a β.data.a
  let u : X.S → Q := glueFun (α := α) (β := β) α.data.u β.data.u
  have key : ∀ z : α.data.pos, ∃ A : Set (E2 × E2), (∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ A = NodedSurface.crossAngle α.dom β.dom z.1 (e z).1 v w) ∧
      ∀ v ∈ A, ∃ q, α.dom.IsDirLimit α.data.u z.1 v.1 q ∧ β.dom.IsDirLimit β.data.u (e z).1 v.2 q := fun z => by
    obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := z.1) (Or.inl (Or.inl z.2))
    have h1 : X.HasEnd k (δ (some P)) 1 P.1 a u (ι z.1) := (hι.hasEnd_iff (a := a) (u := u)).1 (α.isBuilding.end_pos z.1 (Or.inl z.2) P hP)
    have h2 : X.HasEnd k (δ (some P)) (-1) P.1 a u (κ (e z).1) := (hκ.hasEnd_iff (a := a) (u := u)).1 (β.isBuilding.end_neg _ (Or.inl (e z).2) P (by rw [← he, hP]))
    have c1 : ∀ᶠ y in 𝓝[≠] (ι z.1), ContinuousAt a y ∧ ContinuousAt u y := by
      rw [eventually_nhdsWithin_iff, hι.eventually_iff]
      filter_upwards [eventually_nhdsWithin_iff.1 (α.isBuilding.eventually_punct z.1)] with y hy hne
      have h3 := α.isBuilding.continuousAt (hy fun h => hne (congrArg ι h)).1
      exact ⟨(hι.continuousAt_iff (u := a)).1 h3.1, (hι.continuousAt_iff (u := u)).1 h3.2⟩
    have c2 : ∀ᶠ y in 𝓝[≠] (κ (e z).1), ContinuousAt a y ∧ ContinuousAt u y := by
      rw [eventually_nhdsWithin_iff, hκ.eventually_iff]
      filter_upwards [eventually_nhdsWithin_iff.1 (β.isBuilding.eventually_punct (e z).1)] with y hy hne
      have h3 := β.isBuilding.continuousAt (hy fun h => hne (congrArg κ h)).1
      exact ⟨(hκ.continuousAt_iff (u := a)).1 h3.1, (hκ.continuousAt_iff (u := u)).1 h3.2⟩
    obtain ⟨φ, hφ, c, γ, hγ, r1⟩ := h1.exists_rep (Or.inl rfl) (hδ _).le (c1.mono fun _ h => h.1) (c1.mono fun _ h => h.2)
    obtain ⟨φ', hφ', c', γ', hγ', r2⟩ := h2.exists_rep (Or.inr rfl) (hδ _).le (c2.mono fun _ h => h.1) (c2.mono fun _ h => h.2)
    obtain ⟨A, hA, hl⟩ := NodedSurface.exists_matching_angle hk (hδ' _) (hδ' _) hφ hφ' hγ hγ' r1 r2
    refine ⟨A, hA, fun v hv => ?_⟩
    obtain ⟨q, l1, l2⟩ := hl v hv
    refine ⟨q, (hι.isDirLimit_iff (u := u)).2 ?_, (hκ.isDirLimit_iff (u := u)).2 ?_⟩
    · rw [tι]; exact l1
    · rw [tκ]; exact l2
  choose A hA hl using key
  exact ⟨⟨e, he, A, hA, hl⟩, rfl⟩

end Building

end SFT
