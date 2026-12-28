import SFT.MarkedInvariance.UnionGermSum

/-!
# The weighted oriented tangent spaces at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1, 9.3 and 9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3.

* **`tangentWeight_union`**: the weights of the oriented tangent spaces of the sheets `Nᵢ × ℝᵏ` agree with those of the products of the sheets at the two parts, up to the sign `ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization Polyfold.Linearization15 Polyfold.StrongBundle SFT.Orientation
open scoped NNRat

noncomputable section

universe u

namespace SFT

section Frames

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {N N' : Set X} {F : X → G} {T : P.TangentSpace → G}

/-- The positive frames of the image sheet depend only on the oriented tangent space. -/
theorem IsSheetMap.posFrames_congr {c : P.GraphChart n N} {c' : P.GraphChart n N'} (h : IsSheetMap c F T) (h' : IsSheetMap c' F T) (o : P.SubmanifoldOrientation N n) (o' : P.SubmanifoldOrientation N' n) {a : X} (ha : a ∈ N) (ha' : a ∈ N') (e : o.tangent a = o'.tangent a) :
    (h.imageSheet o.tangent).posFrames (F a) = (h'.imageSheet o'.tangent).posFrames (F a) := by
  rw [h.posFrames_imageSheet o ha, h'.posFrames_imageSheet o' ha']
  have h1 : o.frames a = o'.frames a := by
    have h2 : (⟨n, P.submanifoldTangent N a, o.frames a⟩ : P.OrTangent) = ⟨n, P.submanifoldTangent N' a, o'.frames a⟩ := e
    injection h2
  rw [h1]

end Frames

variable {A : SEP.{u}} {f : A.Obj → A.W} {hf : A.B.IsScFredholmSection f} {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} {xb : Fin 3 → A.X.PObj.Level 1} {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet}
  {o : Orx f hf (A.X.PObj.levelVal 1 x) hx} {ob : ∀ b, Orx f hf (A.X.PObj.levelVal 1 (xb b)) (hxb b)}
  {G₁ G₀ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] {k p p' m a₁ a₀ : ℕ}
  {T : A.X.PObj.TangentSpace → (Par k × G₁) × G₀} {T₁ : A.X.PObj.TangentSpace → Par k × G₁} {T₀ : A.X.PObj.TangentSpace → Par k × G₀} {T₂ : A.X.PObj.TangentSpace → Par k × G₂}
  {F : A.Obj → (Par k × G₁) × G₀} {F₁ : A.Obj → Par k × G₁} {F₀ : A.Obj → Par k × G₀} {F₂ : A.Obj → Par k × G₂}
  {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

set_option maxHeartbeats 1600000 in
-- the statement has the sheets at four objects
open Classical in
/-- **The weighted oriented tangent spaces of `Nᵢ × ℝᵏ` and of the products of the sheets at the parts agree**, up to the sign `ε`. The point is `(F₁(x₁), (t', g))`, where `F₀(x₀) = (t, g)`; the sheets at `x₀` do not change if `t` is replaced by `t'`. -/
theorem tangentWeight_union {s : ℚ} (hB : IsUnionBranches hf Λ τ o ob s)
    {N : ι → Set A.Obj} {c : ∀ i, A.X.PObj.GraphChart m (N i)} (h : ∀ i, IsSheetMap (c i) F T) (oN : ∀ i, A.X.PObj.SubmanifoldOrientation (N i) m) {σ : ι → ℚ}
    {M₁ : κ → Set A.Obj} {c₁ : ∀ i, A.X.PObj.GraphChart a₁ (M₁ i)} (h₁ : ∀ i, IsSheetMap (c₁ i) F₁ T₁) (o₁ : ∀ i, A.X.PObj.SubmanifoldOrientation (M₁ i) a₁) {σ₁ : κ → ℚ}
    {M₀ : κ' → Set A.Obj} {c₀ : ∀ i, A.X.PObj.GraphChart a₀ (M₀ i)} (h₀ : ∀ i, IsSheetMap (c₀ i) F₀ T₀) (o₀ : ∀ i, A.X.PObj.SubmanifoldOrientation (M₀ i) a₀) {σ₀ : κ' → ℚ}
    {M₂ : Set A.Obj} {c₂ : A.X.PObj.GraphChart k M₂} (h₂ : IsSheetMap c₂ F₂ T₂) (o₂ : A.X.PObj.SubmanifoldOrientation M₂ k)
    (sN : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 x ∈ N i then σ i * F ((oN i).tangent (A.X.PObj.levelVal 1 x)) else 0) = (linearization f Λ x).sum fun L q => (q : ℚ) * F (linOr hf hx o L))
    (sM₁ : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i then σ₁ i * F ((o₁ i).tangent (A.X.PObj.levelVal 1 (xb 1))) else 0) = (linearization f Λ (xb 1)).sum fun L q => (q : ℚ) * F (linOr hf (hxb 1) (ob 1) L))
    (sM₀ : ∀ F : A.X.PObj.OrTangent → ℚ, (∑ i, if A.X.PObj.levelVal 1 (xb 0) ∈ M₀ i then σ₀ i * F ((o₀ i).tangent (A.X.PObj.levelVal 1 (xb 0))) else 0) = (linearization f Λ (xb 0)).sum fun L q => (q : ℚ) * F (linOr hf (hxb 0) (ob 0) L))
    {K₂ : OpAt A (xb 2)} (w₂ : linearization f Λ (xb 2) K₂ = 1) (hK₂ : ∀ K ∈ (linearization f Λ (xb 2)).support, K = K₂) (hM₂ : A.X.PObj.levelVal 1 (xb 2) ∈ M₂) (e₂ : o₂.tangent (A.X.PObj.levelVal 1 (xb 2)) = linOr hf (hxb 2) (ob 2) K₂)
    (hF : F (A.X.PObj.levelVal 1 x) = (F₁ (A.X.PObj.levelVal 1 (xb 1)), (F₀ (A.X.PObj.levelVal 1 (xb 0))).2)) (hT : ∀ α, T α.1 = (T₁ (τ 1 α).1, (T₀ (τ 0 α).1).2))
    (hv : ∀ L ∈ (linearization f Λ x).support, ∀ α, L α = 0 → (T₀ (τ 0 α).1).1 = (T₁ (τ 1 α).1).1 ∧ (T₂ (τ 2 α).1).1 = (T₁ (τ 1 α).1).1)
    (hE₁ : ∀ i, A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i → ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent (M₁ i) (A.X.PObj.levelVal 1 (xb 1)), T₁ α = (t, 0)) (hE₀ : ∀ i, A.X.PObj.levelVal 1 (xb 0) ∈ M₀ i → ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent (M₀ i) (A.X.PObj.levelVal 1 (xb 0)), T₀ α = (t, 0))
    (hE₂ : ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent M₂ (A.X.PObj.levelVal 1 (xb 2)), T₂ α = (t, 0))
    (hm : m = k + p' + p) (ha₁ : a₁ = k + p') (ha₀ : a₀ = k + p) {s₂ : ℚ} (hs₂ : ∀ v : Fin k → A.X.PObj.tangentFiber (xb 2), (∀ i, K₂ (v i) = 0) → (∀ i, T₂ (v i).1 = (parBasis k i, 0)) → frameSign (linOr hf (hxb 2) (ob 2) K₂) (fun i => (v i).1) = s₂)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hεs : ε = (-1 : ℝ) ^ (p * k) * (s * s₂ : ℚ)) (hd : m + k = a₁ + a₀)
    (iN : ∀ i, F (A.X.PObj.levelVal 1 x) ∈ ((h i).imageSheet (oN i).tangent).carrier → A.X.PObj.levelVal 1 x ∈ N i) (i₁ : ∀ i, F₁ (A.X.PObj.levelVal 1 (xb 1)) ∈ ((h₁ i).imageSheet (o₁ i).tangent).carrier → A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i)
    (i₀ : ∀ i, F₀ (A.X.PObj.levelVal 1 (xb 0)) ∈ ((h₀ i).imageSheet (o₀ i).tangent).carrier → A.X.PObj.levelVal 1 (xb 0) ∈ M₀ i) {t' : Par k}
    (hsh : ∀ i, ((t', (F₀ (A.X.PObj.levelVal 1 (xb 0))).2) ∈ ((h₀ i).imageSheet (o₀ i).tangent).carrier ↔ F₀ (A.X.PObj.levelVal 1 (xb 0)) ∈ ((h₀ i).imageSheet (o₀ i).tangent).carrier) ∧
      ((h₀ i).imageSheet (o₀ i).tangent).posFrames (t', (F₀ (A.X.PObj.levelVal 1 (xb 0))).2) = ((h₀ i).imageSheet (o₀ i).tangent).posFrames (F₀ (A.X.PObj.levelVal 1 (xb 0)))) :
    Sheet.tangentWeight (fun i => ((((h i).imageSheet (oN i).tangent).prod (Sheet.full k)).map (swapE k G₁ G₀)).cast hd) (fun i => (σ i : ℝ)) (F₁ (A.X.PObj.levelVal 1 (xb 1)), (t', (F₀ (A.X.PObj.levelVal 1 (xb 0))).2)) =
      Sheet.tangentWeight (fun z : κ × κ' => (((h₁ z.1).imageSheet (o₁ z.1).tangent).prod ((h₀ z.2).imageSheet (o₀ z.2).tangent)).signed hε) (fun z => (σ₁ z.1 : ℝ) * (σ₀ z.2 : ℝ)) (F₁ (A.X.PObj.levelVal 1 (xb 1)), (t', (F₀ (A.X.PObj.levelVal 1 (xb 0))).2)) := by
  obtain ⟨hinj, κb, hκ, hw⟩ := hB
  let S := fun i => (h i).imageSheet (oN i).tangent
  let S₁ := fun i => (h₁ i).imageSheet (o₁ i).tangent
  let S₀ := fun i => (h₀ i).imageSheet (o₀ i).tangent
  let y₁ := F₁ (A.X.PObj.levelVal 1 (xb 1))
  let y₀ := F₀ (A.X.PObj.levelVal 1 (xb 0))
  have mN : ∀ i, (y₁, y₀.2) ∈ (S i).carrier ↔ A.X.PObj.levelVal 1 x ∈ N i := fun i => by
    rw [← hF]
    exact ⟨iN i, fun hi => ((h i).carrier_imageSheet _).symm.subset ⟨_, hi, rfl⟩⟩
  have m₁ : ∀ i, y₁ ∈ (S₁ i).carrier ↔ A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i := fun i => ⟨i₁ i, fun hi => ((h₁ i).carrier_imageSheet _).symm.subset ⟨_, hi, rfl⟩⟩
  have m₀ : ∀ i, y₀ ∈ (S₀ i).carrier ↔ A.X.PObj.levelVal 1 (xb 0) ∈ M₀ i := fun i => ⟨i₀ i, fun hi => ((h₀ i).carrier_imageSheet _).symm.subset ⟨_, hi, rfl⟩⟩
  let B : ι → Sheet ((Par k × G₁) × (Par k × G₀)) (a₁ + a₀) := fun i => (((S i).prod (Sheet.full k)).map (swapE k G₁ G₀)).cast hd
  let B' : κ → κ' → Sheet ((Par k × G₁) × (Par k × G₀)) (a₁ + a₀) := fun i j => ((S₁ i).prod (S₀ j)).signed hε
  have mB : ∀ i, (y₁, (t', y₀.2)) ∈ (B i).carrier ↔ A.X.PObj.levelVal 1 x ∈ N i := fun i => by
    refine Iff.trans ?_ (mN i)
    change _ ∈ (Sheet.cast hd _).carrier ↔ _
    rw [Sheet.carrier_cast, Sheet.carrier_map]
    constructor
    · rintro ⟨⟨⟨a, b⟩, t⟩, ha, e⟩
      rw [Sheet.carrier_prod, Sheet.carrier_full] at ha
      rw [swapE_apply] at e
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e'
      exact ha.1
    · intro ha
      exact ⟨((y₁, y₀.2), t'), by rw [Sheet.carrier_prod, Sheet.carrier_full]; exact ⟨ha, trivial⟩, swapE_apply _ _ _⟩
  have mB' : ∀ i j, (y₁, (t', y₀.2)) ∈ (B' i j).carrier ↔ A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i ∧ A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j := fun i j => by
    change _ ∈ (Sheet.prod _ _).carrier ↔ _
    rw [Sheet.carrier_prod, mem_prod]
    exact and_congr (m₁ i) ((hsh j).1.trans (m₀ j))
  -- the frames at the point `(y₁, y₀)`
  have fB : ∀ i, A.X.PObj.levelVal 1 x ∈ N i → (B i).posFrames (y₁, (t', y₀.2)) = (B i).posFrames (y₁, y₀) := fun i hi => Sheet.posFrames_swap_congr hd ((mN i).2 hi) ((mN i).2 hi) rfl t' y₀.1
  have fB' : ∀ i j, A.X.PObj.levelVal 1 (xb 1) ∈ M₁ i → A.X.PObj.levelVal 1 (xb 0) ∈ M₀ j → (B' i j).posFrames (y₁, (t', y₀.2)) = (B' i j).posFrames (y₁, y₀) := fun i j hi hj =>
    Sheet.posFrames_prod_congr hε ((m₁ i).2 hi) ((m₁ i).2 hi) ((hsh j).1.2 ((m₀ j).2 hj)) ((m₀ j).2 hj) rfl (hsh j).2
  have key := sum_sets_union (Φ := fun i => (B i).posFrames (y₁, y₀)) (Ψ := fun i j => (B' i j).posFrames (y₁, y₀)) sN sM₁ sM₀ κb (fun L hL => (hκ L hL).1) hw w₂ hK₂
    (fun i j hi hj e => Sheet.posFrames_swap_congr hd ((mN i).2 hi) ((mN j).2 hj) (by
      have h3 := (h i).posFrames_congr (h j) (oN i) (oN j) hi hj e
      rwa [hF] at h3) y₀.1 y₀.1)
    (fun i j i' j' hi hj e hi' hj' e' => Sheet.posFrames_prod_congr hε ((m₁ i).2 hi) ((m₁ j).2 hj) ((m₀ i').2 hi') ((m₀ j').2 hj') ((h₁ i).posFrames_congr (h₁ j) (o₁ i) (o₁ j) hi hj e) ((h₀ i').posFrames_congr (h₀ j') (o₀ i') (o₀ j') hi' hj' e'))
    fun L hL i j j' hi e hj e₁ hj' e₀ => by
      obtain ⟨k1, k2, k3⟩ := hκ L hL
      have k4 : κb L 2 = K₂ := hK₂ _ (k1 2)
      exact posFrames_branch (K := κb L) hinj k2 (fun a b c => k3 a b c) (h i) (h₁ j) (h₀ j') h₂ (oN i) (o₁ j) (o₀ j') o₂ hi hj hj' hM₂ e e₁ e₀ (k4 ▸ e₂) hF (fun α _ => hT α) (fun α hα => (hv L hL α hα).1) (fun α hα => (hv L hL α hα).2)
        (hE₁ j hj) (hE₀ j' hj') hE₂ hm ha₁ ha₀ (by rw [k4]; exact hs₂) hε hεs hd
  funext U
  unfold Sheet.tangentWeight
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((key U).trans (Finset.sum_congr rfl fun z _ => ?_))
  · refine if_congr ⟨fun hh => ?_, fun hh => ?_⟩ rfl rfl
    · have hi := (mB i).1 hh.1
      exact ⟨hi, (fB i hi).symm.trans hh.2⟩
    · exact ⟨(mB i).2 hh.1, (fB i hh.1).trans hh.2⟩
  · refine if_congr ⟨fun hh => ?_, fun hh => ?_⟩ rfl rfl
    · exact ⟨(mB' z.1 z.2).2 hh.1, (fB' _ _ hh.1.1 hh.1.2).trans hh.2⟩
    · have hi := (mB' z.1 z.2).1 hh.1
      exact ⟨hi, (fB' _ _ hi.1 hi.2).symm.trans hh.2⟩

end SFT
