import SFT.MarkedInvariance.UnionGermWeights

/-!
# One branch at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3.

* `Sheet.posFrames_prod_congr`, `Sheet.posFrames_swap_congr`: the positive frames of products depend only on those of the factors.
* **`posFrames_branch`**: let `L` be a branch at a union and `K₀`, `K₁`, `K₂` its parts. The oriented tangent space of the sheet of `L`, times `ℝᵏ`, corresponds to that of the product of the sheets of `K₁` and `K₀`, with the sign `(-1)^{pk} s s₂`; here `s` is the sign of the union and `s₂` the sign of the values on the kernel of `K₂`.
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

namespace Sheet

variable {E E' G₁ G₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] {p q k m n : ℕ}

theorem posFrames_prod_congr {S T : Sheet E p} {S' T' : Sheet E' q} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {y z : E} {y' z' : E'} (hy : y ∈ S.carrier) (hz : z ∈ T.carrier) (hy' : y' ∈ S'.carrier) (hz' : z' ∈ T'.carrier) (h : S.posFrames y = T.posFrames z) (h' : S'.posFrames y' = T'.posFrames z') :
    ((S.prod S').signed hε).posFrames (y, y') = ((T.prod T').signed hε).posFrames (z, z') := by
  rw [posFrames_signed_prod _ _ hε hy hy', posFrames_signed_prod _ _ hε hz hz', h, h']

theorem posFrames_swap_congr {N N' : Sheet ((Par k × G₁) × G₀) m} (hm : m + k = n) {y z : Par k × G₁} {g g' : G₀} (hy : (y, g) ∈ N.carrier) (hz : (z, g') ∈ N'.carrier) (h : N.posFrames (y, g) = N'.posFrames (z, g')) (t t' : Par k) :
    (((N.prod (full k)).map (swapE k G₁ G₀)).cast hm).posFrames (y, (t, g)) = (((N'.prod (full k)).map (swapE k G₁ G₀)).cast hm).posFrames (z, (t', g')) := by
  have h1 : (N.prod (full k)).posFrames ((y, g), t) = (N'.prod (full k)).posFrames ((z, g'), t') := by
    rw [← signed_one_posFrames, ← signed_one_posFrames (N'.prod (full k))]
    exact posFrames_prod_congr _ hy hz (by rw [carrier_full]; trivial) (by rw [carrier_full]; trivial) h (posFrames_eq_of_isFrame (isFrame_full t) (isFrame_full t'))
  rw [posFrames_cast, posFrames_cast]
  have h2 := posFrames_map (N.prod (full k)) (swapE k G₁ G₀) ((y, g), t)
  have h3 := posFrames_map (N'.prod (full k)) (swapE k G₁ G₀) ((z, g'), t')
  rw [swapE_apply] at h2 h3
  rw [h2, h3, h1]

end Sheet

variable {A : SEP.{u}} {f : A.Obj → A.W} {hf : A.B.IsScFredholmSection f} {x : A.X.PObj.Level 1} {xb : Fin 3 → A.X.PObj.Level 1} {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet}
  {o : Orx f hf (A.X.PObj.levelVal 1 x) hx} {ob : ∀ b, Orx f hf (A.X.PObj.levelVal 1 (xb b)) (hxb b)}

/-- **The sign of a branch at a union**, for the frames `(a, b, c)`: this is the condition in `IsUnionBranches`. -/
def BranchSign (τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)) (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (ob : ∀ b, Orx f hf (A.X.PObj.levelVal 1 (xb b)) (hxb b)) (s : ℚ) (L : OpAt A x) (K : ∀ b, OpAt A (xb b)) : Prop :=
  ∀ {m q p : ℕ} (a : Fin m → A.X.PObj.tangentFiber x) (b : Fin q → A.X.PObj.tangentFiber x) (c : Fin p → A.X.PObj.tangentFiber x), (∀ i, L (a i) = 0) → (∀ i, L (b i) = 0) → (∀ i, L (c i) = 0) →
    (∀ i, τ 0 (b i) = 0 ∧ τ 2 (b i) = 0) → (∀ i, τ 1 (c i) = 0 ∧ τ 2 (c i) = 0) →
    LinearIndependent ℝ (Fin.append (fun i => τ 0 (a i)) fun i => τ 0 (c i)) → LinearIndependent ℝ (Fin.append (fun i => τ 1 (a i)) fun i => τ 1 (b i)) → LinearIndependent ℝ (fun i => τ 2 (a i)) →
    m + q + p = finrank ℝ (LinearMap.ker L) → m + p = finrank ℝ (LinearMap.ker (K 0)) → m + q = finrank ℝ (LinearMap.ker (K 1)) → m = finrank ℝ (LinearMap.ker (K 2)) →
    frameSign (linOr hf hx o L) (fun i => (Fin.append (Fin.append a b) c i).1) = s * frameSign (linOr hf (hxb 0) (ob 0) (K 0)) (fun i => (Fin.append (fun i => τ 0 (a i)) (fun i => τ 0 (c i)) i).1) *
      frameSign (linOr hf (hxb 1) (ob 1) (K 1)) (fun i => (Fin.append (fun i => τ 1 (a i)) (fun i => τ 1 (b i)) i).1) * frameSign (linOr hf (hxb 2) (ob 2) (K 2)) fun i => (τ 2 (a i)).1

variable {G₁ G₀ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] {k p p' m a₁ a₀ : ℕ}
  {T : A.X.PObj.TangentSpace → (Par k × G₁) × G₀} {T₁ : A.X.PObj.TangentSpace → Par k × G₁} {T₀ : A.X.PObj.TangentSpace → Par k × G₀} {T₂ : A.X.PObj.TangentSpace → Par k × G₂}
  {F : A.Obj → (Par k × G₁) × G₀} {F₁ : A.Obj → Par k × G₁} {F₀ : A.Obj → Par k × G₀} {F₂ : A.Obj → Par k × G₂}

theorem linearIndependent_append₃ {V V₀ V₁ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁] (D₀ : V →ₗ[ℝ] V₀) (D₁ : V →ₗ[ℝ] V₁) {a : Fin k → V} {b : Fin p' → V} {c : Fin p → V} (hc : ∀ j, D₁ (c j) = 0)
    (h₀ : LinearIndependent ℝ (Fin.append (fun i => D₀ (a i)) fun i => D₀ (c i))) (h₁ : LinearIndependent ℝ (Fin.append (fun i => D₁ (a i)) fun i => D₁ (b i))) : LinearIndependent ℝ (Fin.append (Fin.append a b) c) := by
  rw [Fintype.linearIndependent_iff] at h₀ h₁ ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right] at hg
  have h2 := congrArg D₁ hg
  rw [map_add, map_sum, map_sum, map_zero] at h2
  simp only [map_smul, hc, smul_zero, Finset.sum_const_zero, add_zero] at h2
  have h3 := h₁ (fun i => g (Fin.castAdd p i)) (by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_) h2
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp)
  simp only [h3, zero_smul, Finset.sum_const_zero, zero_add] at hg
  have h4 := h₀ (Fin.append 0 fun j => g (Fin.natAdd (k + p') j)) (by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    have h5 := congrArg D₀ hg
    rw [map_sum, map_zero] at h5
    simpa only [map_smul] using h5)
  intro i
  refine Fin.addCases (fun i => h3 i) (fun j => ?_) i
  have h5 := h4 (Fin.natAdd k j)
  rwa [Fin.append_right] at h5

/-- The coordinates on the kernel of a branch are injective, and all changes of the value occur. -/
theorem kernel_values {y : A.X.PObj.Level 1} {K : OpAt A y} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (P : A.X.PObj.tangentFiber y →ₗ[ℝ] Par k × G) (T' : A.X.PObj.TangentSpace → Par k × G) (M : Set A.Obj) (h1 : ∀ α : A.X.PObj.tangentFiber y, T' α.1 = P α)
    (h2 : ∀ α, K α = 0 ↔ α.1 ∈ A.X.PObj.submanifoldTangent M (A.X.PObj.levelVal 1 y)) (h3 : InjOn T' (A.X.PObj.submanifoldTangent M (A.X.PObj.levelVal 1 y))) (h4 : ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent M (A.X.PObj.levelVal 1 y), T' α = (t, 0)) :
    Injective (P ∘ₗ (LinearMap.ker K).subtype) ∧ ∀ t, ∃ u, (P ∘ₗ (LinearMap.ker K).subtype) u = (t, 0) := by
  refine ⟨fun u u' hu => Subtype.ext (Subtype.ext (h3 ((h2 _).1 u.2) ((h2 _).1 u'.2) ((h1 _).trans (Eq.trans hu (h1 _).symm)))), fun t => ?_⟩
  obtain ⟨α, hα, hαt⟩ := h4 t
  have h5 : α ∈ A.X.PObj.tangentFiber y := A.X.PObj.levelVal_injective 1 hα.1
  exact ⟨⟨⟨α, h5⟩, (h2 ⟨α, h5⟩).2 hα⟩, (h1 ⟨α, h5⟩).symm.trans hαt⟩

/-- The kernel of a branch with a sheet is finite dimensional. -/
theorem finite_ker {y : A.X.PObj.Level 1} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {M : Set A.Obj} {c : A.X.PObj.GraphChart n M} {F : A.Obj → G} {T' : A.X.PObj.TangentSpace → G} (h' : IsSheetMap c F T') (o' : A.X.PObj.SubmanifoldOrientation M n) (hy : A.X.PObj.levelVal 1 y ∈ M) (K' : OpAt A y)
    (h2 : ∀ α, K' α = 0 ↔ α.1 ∈ A.X.PObj.submanifoldTangent M (A.X.PObj.levelVal 1 y)) : FiniteDimensional ℝ (LinearMap.ker K') := by
  obtain ⟨P, hP⟩ := h'.exists_linear hy
  let P' : LinearMap.ker K' →ₗ[ℝ] LinearMap.range ((h'.imageSheet o'.tangent).dφ (c.coord (A.X.PObj.levelVal 1 y)) : Par n →ₗ[ℝ] G) := (P ∘ₗ (LinearMap.ker K').subtype).codRestrict _ fun v => (h'.mem_range_iff _ hy _).2 ⟨_, (h2 _).1 v.2, hP _⟩
  refine FiniteDimensional.of_injective P' fun u u' hu => Subtype.ext (Subtype.ext (h'.inj _ hy ((h2 _).1 u.2) ((h2 _).1 u'.2) ?_))
  exact (hP _).trans ((congrArg Subtype.val hu : P u.1 = P u'.1).trans (hP _).symm)

/-- **A basis of the kernel of a branch gives a frame of its sheet**, with the sign for the oriented kernel. -/
theorem isFrame_of_ker {y : A.X.PObj.Level 1} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n l : ℕ} {M : Set A.Obj} {c : A.X.PObj.GraphChart n M} {F : A.Obj → G} {T' : A.X.PObj.TangentSpace → G} (h' : IsSheetMap c F T') (o' : A.X.PObj.SubmanifoldOrientation M n) (hy : A.X.PObj.levelVal 1 y ∈ M) {K : OpAt A y}
    (hk : ∀ α, K α = 0 ↔ α.1 ∈ A.X.PObj.submanifoldTangent M (A.X.PObj.levelVal 1 y)) (hl : l = n) {w : Fin l → A.X.PObj.tangentFiber y} (hw : ∀ i, K (w i) = 0) (hli : LinearIndependent ℝ w) {u : Fin l → G} (hu : ∀ i, T' (w i).1 = u i) {g : A.X.PObj.OrTangent} (hg : o'.tangent (A.X.PObj.levelVal 1 y) = g) :
    (h'.imageSheet o'.tangent).IsFrame (F (A.X.PObj.levelVal 1 y)) u (frameSign g fun i => (w i).1 : ℝ) := by
  subst hg
  obtain ⟨P, hP⟩ := h'.exists_linear hy
  have h1 : LinearIndependent ℝ fun i => T' (w i).1 := by
    let w' : Fin l → LinearMap.ker K := fun i => ⟨w i, hw i⟩
    have h2 : LinearIndependent ℝ w' := LinearIndependent.of_comp (LinearMap.ker K).subtype hli
    have h3 := h2.map' (P ∘ₗ (LinearMap.ker K).subtype) (LinearMap.ker_eq_bot.2 fun u u' hu => Subtype.ext (Subtype.ext (h'.inj _ hy ((hk _).1 u.2) ((hk _).1 u'.2) ((hP _).trans (Eq.trans hu (hP _).symm)))))
    have h4 : (fun i => T' (w i).1) = (P ∘ₗ (LinearMap.ker K).subtype) ∘ w' := funext fun i => hP _
    rw [h4]; exact h3
  have h5 := h'.isFrame_imageSheet o' hy hl (fun i => (hk _).1 (hw i)) h1
  rwa [show (fun i => T' (w i).1) = u from funext hu] at h5

theorem coe_append {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) {n q : ℕ} (u : Fin n → W) (u' : Fin q → W) : (fun i => ((Fin.append u u' i : W) : V)) = Fin.append (fun i => (u i : V)) fun i => (u' i : V) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem linearIndependent_coe_append {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) {n q : ℕ} {u : Fin n → W} {u' : Fin q → W} (h : LinearIndependent ℝ (Fin.append u u')) : LinearIndependent ℝ (Fin.append (fun i => (u i : V)) fun i => (u' i : V)) := by
  rw [← coe_append]; exact h.map' W.subtype (Submodule.ker_subtype _)

set_option maxHeartbeats 800000 in
-- the statement has four kernels
/-- **The frame `(a, b, c)` of a branch at a union**: `exists_union_frame` for kernels of linear maps. -/
theorem exists_branch_frame {V V₁ V₀ V₂ W W₁ W₀ W₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₀] [Module ℝ W₀] [AddCommGroup W₂] [Module ℝ W₂]
    {L : V →ₗ[ℝ] W} {K₁ : V₁ →ₗ[ℝ] W₁} {K₀ : V₀ →ₗ[ℝ] W₀} {K₂ : V₂ →ₗ[ℝ] W₂} {τ₁ : V →ₗ[ℝ] V₁} {τ₀ : V →ₗ[ℝ] V₀} {τ₂ : V →ₗ[ℝ] V₂} (hinj : ∀ α, τ₀ α = 0 → τ₁ α = 0 → α = 0) (hκ₁ : ∀ α, L α = 0 → K₁ (τ₁ α) = 0) (hκ₀ : ∀ α, L α = 0 → K₀ (τ₀ α) = 0) (hκ₂ : ∀ α, L α = 0 → K₂ (τ₂ α) = 0)
    (_ : FiniteDimensional ℝ (LinearMap.ker L)) (_ : FiniteDimensional ℝ (LinearMap.ker K₁)) (_ : FiniteDimensional ℝ (LinearMap.ker K₀)) (_ : FiniteDimensional ℝ (LinearMap.ker K₂))
    (P₁ : V₁ →ₗ[ℝ] Par k × G₁) (P₀ : V₀ →ₗ[ℝ] Par k × G₀) (P₂ : V₂ →ₗ[ℝ] Par k × G₂)
    (i₁ : Injective (P₁ ∘ₗ (LinearMap.ker K₁).subtype)) (i₀ : Injective (P₀ ∘ₗ (LinearMap.ker K₀).subtype)) (i₂ : Injective (P₂ ∘ₗ (LinearMap.ker K₂).subtype)) (hv₀ : ∀ α, L α = 0 → (P₀ (τ₀ α)).1 = (P₁ (τ₁ α)).1) (hv₂ : ∀ α, L α = 0 → (P₂ (τ₂ α)).1 = (P₁ (τ₁ α)).1)
    (l₁ : ∀ t, ∃ u, (P₁ ∘ₗ (LinearMap.ker K₁).subtype) u = (t, 0)) (l₀ : ∀ t, ∃ u, (P₀ ∘ₗ (LinearMap.ker K₀).subtype) u = (t, 0)) (l₂ : ∀ t, ∃ u, (P₂ ∘ₗ (LinearMap.ker K₂).subtype) u = (t, 0))
    (d : finrank ℝ (LinearMap.ker L) = k + p' + p) (d₁ : finrank ℝ (LinearMap.ker K₁) = k + p') (d₀ : finrank ℝ (LinearMap.ker K₀) = k + p) (d₂ : finrank ℝ (LinearMap.ker K₂) = k) :
    ∃ (a : Fin k → V) (b : Fin p' → V) (c : Fin p → V), ((∀ i, L (a i) = 0) ∧ (∀ i, L (b i) = 0) ∧ ∀ i, L (c i) = 0) ∧
      (∀ i, P₁ (τ₁ (a i)) = (parBasis k i, 0) ∧ P₀ (τ₀ (a i)) = (parBasis k i, 0) ∧ P₂ (τ₂ (a i)) = (parBasis k i, 0)) ∧ (∀ j, τ₀ (b j) = 0 ∧ τ₂ (b j) = 0) ∧ (∀ j, (P₁ (τ₁ (b j))).1 = 0) ∧ (∀ j, τ₁ (c j) = 0 ∧ τ₂ (c j) = 0) ∧ (∀ j, (P₀ (τ₀ (c j))).1 = 0) ∧
      LinearIndependent ℝ (Fin.append (fun i => τ₀ (a i)) fun i => τ₀ (c i)) ∧ LinearIndependent ℝ (Fin.append (fun i => τ₁ (a i)) fun i => τ₁ (b i)) ∧ LinearIndependent ℝ (fun i => τ₂ (a i)) := by
  let D₁ : LinearMap.ker L →ₗ[ℝ] LinearMap.ker K₁ := (τ₁ ∘ₗ (LinearMap.ker L).subtype).codRestrict _ fun v => hκ₁ v.1 v.2
  let D₀ : LinearMap.ker L →ₗ[ℝ] LinearMap.ker K₀ := (τ₀ ∘ₗ (LinearMap.ker L).subtype).codRestrict _ fun v => hκ₀ v.1 v.2
  let D₂ : LinearMap.ker L →ₗ[ℝ] LinearMap.ker K₂ := (τ₂ ∘ₗ (LinearMap.ker L).subtype).codRestrict _ fun v => hκ₂ v.1 v.2
  obtain ⟨a, b, c, ha, hb, hc, li₀, li₁, li₂⟩ := exists_union_frame (k := k) (p := p) (p' := p') D₁ D₀ D₂ (P₁ ∘ₗ (LinearMap.ker K₁).subtype) (P₀ ∘ₗ (LinearMap.ker K₀).subtype) (P₂ ∘ₗ (LinearMap.ker K₂).subtype) i₁ i₀ i₂
    (fun v h1 h0 => Subtype.ext (hinj v.1 (congrArg Subtype.val h0) (congrArg Subtype.val h1))) (fun v => hv₀ v.1 v.2) (fun v => hv₂ v.1 v.2) (parBasis k) l₁ l₀ l₂ d d₁ d₀ d₂
  have r₀ := linearIndependent_coe_append (LinearMap.ker K₀) li₀
  have r₁ := linearIndependent_coe_append (LinearMap.ker K₁) li₁
  have r₂ : LinearIndependent ℝ fun i => (D₂ (a i)).1 := li₂.map' (LinearMap.ker K₂).subtype (Submodule.ker_subtype _)
  have c₁ : ∀ v, (D₁ v).1 = τ₁ v.1 := fun _ => rfl
  have c₀ : ∀ v, (D₀ v).1 = τ₀ v.1 := fun _ => rfl
  have c₂ : ∀ v, (D₂ v).1 = τ₂ v.1 := fun _ => rfl
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, c₁, c₀, c₂] at ha hb hc r₀ r₁ r₂
  have z₀ : ∀ v, D₀ v = 0 → τ₀ v.1 = 0 := fun v hv => by rw [← c₀, hv]; rfl
  have z₁ : ∀ v, D₁ v = 0 → τ₁ v.1 = 0 := fun v hv => by rw [← c₁, hv]; rfl
  have z₂ : ∀ v, D₂ v = 0 → τ₂ v.1 = 0 := fun v hv => by rw [← c₂, hv]; rfl
  refine ⟨fun i => (a i).1, fun i => (b i).1, fun i => (c i).1, ⟨fun i => LinearMap.mem_ker.1 (a i).2, fun i => LinearMap.mem_ker.1 (b i).2, fun i => LinearMap.mem_ker.1 (c i).2⟩, ha, ?_, ?_, ?_, ?_, r₀, r₁, r₂⟩
  · exact fun j => ⟨z₀ _ (hb j).1, z₂ _ (hb j).2.1⟩
  · exact fun j => (hb j).2.2
  · exact fun j => ⟨z₁ _ (hc j).1, z₂ _ (hc j).2.1⟩
  · exact fun j => (hc j).2.2

theorem append_zero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (φ : V →ₗ[ℝ] W) {n q : ℕ} {u : Fin n → V} {u' : Fin q → V} (h : ∀ i, φ (u i) = 0) (h' : ∀ i, φ (u' i) = 0) (i : Fin (n + q)) : φ (Fin.append u u' i) = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; exact h i
  · rw [Fin.append_right]; exact h' i

set_option maxHeartbeats 3200000 in
-- the statement has the sheets at four objects
/-- **The oriented tangent space of a branch at a union.** -/
theorem posFrames_branch {s : ℚ} {L : OpAt A x} {K : ∀ b, OpAt A (xb b)} (hinj : ∀ α, τ 0 α = 0 → τ 1 α = 0 → α = 0) (hκ : ∀ α, L α = 0 → ∀ b, K b (τ b α) = 0) (hsign : BranchSign τ o ob s L K)
    {N M₁ M₀ M₂ : Set A.Obj} {c : A.X.PObj.GraphChart m N} {c₁ : A.X.PObj.GraphChart a₁ M₁} {c₀ : A.X.PObj.GraphChart a₀ M₀} {c₂ : A.X.PObj.GraphChart k M₂} (h : IsSheetMap c F T) (h₁ : IsSheetMap c₁ F₁ T₁) (h₀ : IsSheetMap c₀ F₀ T₀) (h₂ : IsSheetMap c₂ F₂ T₂)
    (oN : A.X.PObj.SubmanifoldOrientation N m) (o₁ : A.X.PObj.SubmanifoldOrientation M₁ a₁) (o₀ : A.X.PObj.SubmanifoldOrientation M₀ a₀) (o₂ : A.X.PObj.SubmanifoldOrientation M₂ k)
    (hN : A.X.PObj.levelVal 1 x ∈ N) (hM₁ : A.X.PObj.levelVal 1 (xb 1) ∈ M₁) (hM₀ : A.X.PObj.levelVal 1 (xb 0) ∈ M₀) (hM₂ : A.X.PObj.levelVal 1 (xb 2) ∈ M₂)
    (e : oN.tangent (A.X.PObj.levelVal 1 x) = linOr hf hx o L) (e₁ : o₁.tangent (A.X.PObj.levelVal 1 (xb 1)) = linOr hf (hxb 1) (ob 1) (K 1)) (e₀ : o₀.tangent (A.X.PObj.levelVal 1 (xb 0)) = linOr hf (hxb 0) (ob 0) (K 0)) (e₂ : o₂.tangent (A.X.PObj.levelVal 1 (xb 2)) = linOr hf (hxb 2) (ob 2) (K 2))
    (hF : F (A.X.PObj.levelVal 1 x) = (F₁ (A.X.PObj.levelVal 1 (xb 1)), (F₀ (A.X.PObj.levelVal 1 (xb 0))).2)) (hT : ∀ α, L α = 0 → T α.1 = (T₁ (τ 1 α).1, (T₀ (τ 0 α).1).2))
    (hv₀ : ∀ α, L α = 0 → (T₀ (τ 0 α).1).1 = (T₁ (τ 1 α).1).1) (hv₂ : ∀ α, L α = 0 → (T₂ (τ 2 α).1).1 = (T₁ (τ 1 α).1).1)
    (hE₁ : ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent M₁ (A.X.PObj.levelVal 1 (xb 1)), T₁ α = (t, 0)) (hE₀ : ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent M₀ (A.X.PObj.levelVal 1 (xb 0)), T₀ α = (t, 0)) (hE₂ : ∀ t, ∃ α ∈ A.X.PObj.submanifoldTangent M₂ (A.X.PObj.levelVal 1 (xb 2)), T₂ α = (t, 0))
    (hm : m = k + p' + p) (ha₁ : a₁ = k + p') (ha₀ : a₀ = k + p) {s₂ : ℚ} (hs₂ : ∀ v : Fin k → A.X.PObj.tangentFiber (xb 2), (∀ i, K 2 (v i) = 0) → (∀ i, T₂ (v i).1 = (parBasis k i, 0)) → frameSign (linOr hf (hxb 2) (ob 2) (K 2)) (fun i => (v i).1) = s₂)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hεs : ε = (-1 : ℝ) ^ (p * k) * (s * s₂ : ℚ)) (hd : m + k = a₁ + a₀) :
    ((((h.imageSheet oN.tangent).prod (Sheet.full k)).map (swapE k G₁ G₀)).cast hd).posFrames (F₁ (A.X.PObj.levelVal 1 (xb 1)), F₀ (A.X.PObj.levelVal 1 (xb 0))) =
      (((h₁.imageSheet o₁.tangent).prod (h₀.imageSheet o₀.tangent)).signed hε).posFrames (F₁ (A.X.PObj.levelVal 1 (xb 1)), F₀ (A.X.PObj.levelVal 1 (xb 0))) := by
  classical
  obtain ⟨d, hk⟩ := ker_of_sheet h.dim oN hN e
  obtain ⟨d₁, hk₁⟩ := ker_of_sheet h₁.dim o₁ hM₁ e₁
  obtain ⟨d₀, hk₀⟩ := ker_of_sheet h₀.dim o₀ hM₀ e₀
  obtain ⟨d₂, hk₂⟩ := ker_of_sheet h₂.dim o₂ hM₂ e₂
  obtain ⟨P₁, hP₁⟩ := h₁.exists_linear hM₁
  obtain ⟨P₀, hP₀⟩ := h₀.exists_linear hM₀
  obtain ⟨P₂, hP₂⟩ := h₂.exists_linear hM₂
  let D : ∀ b, LinearMap.ker L →ₗ[ℝ] LinearMap.ker (K b) := fun b => (τ b ∘ₗ (LinearMap.ker L).subtype).codRestrict _ fun v => hκ v.1 v.2 b
  obtain ⟨i₁, l₁⟩ := kernel_values P₁ T₁ M₁ hP₁ hk₁ (h₁.inj _ hM₁) hE₁
  obtain ⟨i₀, l₀⟩ := kernel_values P₀ T₀ M₀ hP₀ hk₀ (h₀.inj _ hM₀) hE₀
  obtain ⟨i₂, l₂⟩ := kernel_values P₂ T₂ M₂ hP₂ hk₂ (h₂.inj _ hM₂) hE₂
  have w₀ : ∀ α, L α = 0 → (P₀ (τ 0 α)).1 = (P₁ (τ 1 α)).1 := fun α hα => by have h3 := hv₀ α hα; rwa [hP₀, hP₁] at h3
  have w₂ : ∀ α, L α = 0 → (P₂ (τ 2 α)).1 = (P₁ (τ 1 α)).1 := fun α hα => by have h3 := hv₂ α hα; rwa [hP₂, hP₁] at h3
  obtain ⟨a, b, c', ⟨La, Lb, Lc⟩, ha, hb, hb₁, hc, hc₀, li₀, li₁, li₂⟩ := exists_branch_frame hinj (fun α hα => hκ α hα 1) (fun α hα => hκ α hα 0) (fun α hα => hκ α hα 2) (finite_ker h oN hN L hk) (finite_ker h₁ o₁ hM₁ (K 1) hk₁) (finite_ker h₀ o₀ hM₀ (K 0) hk₀) (finite_ker h₂ o₂ hM₂ (K 2) hk₂) P₁ P₀ P₂ i₁ i₀ i₂ w₀ w₂ l₁ l₀ l₂ (d.trans hm) (d₁.trans ha₁) (d₀.trans ha₀) d₂
  have li : LinearIndependent ℝ (Fin.append (Fin.append a b) c') := linearIndependent_append₃ (τ 0) (τ 1) (fun j => (hc j).1) li₀ li₁
  let v : Fin p' → G₁ := fun j => (P₁ (τ 1 (b j))).2
  let w : Fin p → G₀ := fun j => (P₀ (τ 0 (c' j))).2
  have f₁ := isFrame_of_ker h₁ o₁ hM₁ hk₁ ha₁.symm (append_zero (K 1) (fun i => hκ _ (La i) 1) fun i => hκ _ (Lb i) 1) li₁ (u := Sheet.partFrame v) (fun i => by
    rw [hP₁]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Sheet.partFrame, Fin.append_left]; exact (ha i).1
    · rw [Fin.append_right, Sheet.partFrame, Fin.append_right]; exact Prod.ext (hb₁ i) rfl) e₁
  have f₀ := isFrame_of_ker h₀ o₀ hM₀ hk₀ ha₀.symm (append_zero (K 0) (fun i => hκ _ (La i) 0) fun i => hκ _ (Lc i) 0) li₀ (u := Sheet.partFrame w) (fun i => by
    rw [hP₀]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Sheet.partFrame, Fin.append_left]; exact (ha i).2.1
    · rw [Fin.append_right, Sheet.partFrame, Fin.append_right]; exact Prod.ext (hc₀ i) rfl) e₀
  have hL := append_zero L (append_zero L La Lb) Lc
  have fN := isFrame_of_ker h oN hN hk hm.symm hL li (u := Sheet.unionFrame v w) (fun i => by
    rw [hT _ (hL i), hP₁, hP₀]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Sheet.unionFrame, Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Sheet.partFrame, Fin.append_left, (ha i).1, (ha i).2.1]
      · rw [Fin.append_right, Sheet.partFrame, Fin.append_right, (hb i).1, map_zero]
        exact Prod.ext (Prod.ext (hb₁ i) rfl) rfl
    · rw [Fin.append_right, Sheet.unionFrame, Fin.append_right, (hc i).1, map_zero]) e
  have hsg := hsign a b c' La Lb Lc hb hc li₀ li₁ li₂ (hm.symm.trans d.symm) (ha₀.symm.trans d₀.symm) (ha₁.symm.trans d₁.symm) d₂.symm
  rw [hs₂ (fun i => τ 2 (a i)) (fun i => hκ _ (La i) 2) fun i => (hP₂ _).trans (ha i).2.2] at hsg
  rw [hsg, hF] at fN
  refine Sheet.posFrames_union fN f₁ f₀ hd hε ?_
  rw [hεs]
  push_cast
  ring

end SFT
