import SFT.Orientation.DetSum
import Polyfold.Chapter6.ChartTransfer

/-!
# Orientations along families of Fredholm operators

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Sections 6.5–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1.

Let `f : B → {Fredholm operators E → F}` be continuous. An orientation along `f` is a choice of a ray `o b` of `det (f b)` which is locally constant in the local charts of the determinant bundle (`IsOrn f o`). It is the same
as an orientation of the line bundle `f^* DET` (`isOrn_iff`).

* `sumRay r r'`: the sum of rays of `det T` and `det S`, by the signed direct sum `detSum`.
* **`IsOrn.sum`**: the sum of orientations along `f` and `f'` is an orientation along `f ⊕ f'`. This is the continuity of the signed direct sum in the topology of the determinant bundle.
* **`IsOrn.conj`**: conjugation by isomorphisms.
* `IsOrn.comp`, `IsOrn.eq_of_eq`: pullback, and uniqueness over a connected space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Bundle Topology Set Filter

noncomputable section

namespace SFT.Orientation

/-! ## 1. Rays read in a chart -/

section Rays

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The rays of `det S`: the two orientations of a Fredholm operator. -/
abbrev Or (S : FredholmOp E F) : Type _ := Module.Ray ℝ (DetFiber S)

/-- The ray `r` of `det S` has the sign of `s` in the chart `c`. -/
def Pos (c : LocalDetChart E F) (s : ℝ) (S : FredholmOp E F) (r : Or S) : Prop :=
  S ∈ c.baseSet ∧ ∃ (x : DetFiber S) (hx : x ≠ 0), r = rayOfNeZero ℝ x hx ∧ 0 < s * c.coord S x

theorem coord_ne_zero' (c : LocalDetChart E F) {S : FredholmOp E F} (hS : S ∈ c.baseSet) {x : DetFiber S} (hx : x ≠ 0) : c.coord S x ≠ 0 := fun h => hx (by
  rw [← c.coordInv_coord hS x, h, map_zero])

theorem sameRay_iff_coord (c : LocalDetChart E F) {S : FredholmOp E F} (hS : S ∈ c.baseSet) {x y : DetFiber S} (hx : x ≠ 0) (hy : y ≠ 0) : SameRay ℝ x y ↔ 0 < c.coord S x * c.coord S y := by
  rw [← sameRay_real_iff (coord_ne_zero' c hS hx) (coord_ne_zero' c hS hy)]
  refine ⟨fun h => h.map (c.coord S), fun h => ?_⟩
  have := h.map (c.coordInv S)
  rwa [c.coordInv_coord hS, c.coordInv_coord hS] at this

theorem pos_ray_iff (c : LocalDetChart E F) (s : ℝ) {S : FredholmOp E F} (hS : S ∈ c.baseSet) {x : DetFiber S} (hx : x ≠ 0) : Pos c s S (rayOfNeZero ℝ x hx) ↔ 0 < s * c.coord S x := by
  refine ⟨fun ⟨_, y, hy, h1, h2⟩ => ?_, fun h => ⟨hS, x, hx, rfl, h⟩⟩
  have h3 := (sameRay_iff_coord c hS hx hy).1 ((ray_eq_iff hx hy).1 h1)
  have h4 : 0 < (s * c.coord S x) * (c.coord S y * c.coord S y) := by
    have := mul_pos h2 h3
    calc (0 : ℝ) < s * c.coord S y * (c.coord S x * c.coord S y) := this
      _ = _ := by ring
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 (coord_ne_zero' c hS hy))).1 h4

theorem pos_unique (c : LocalDetChart E F) {s s' : ℝ} (hs : 0 < s * s') {S : FredholmOp E F} {r r' : Or S} (h : Pos c s S r) (h' : Pos c s' S r') : r = r' := by
  obtain ⟨hS, x, hx, rfl, h1⟩ := h
  obtain ⟨-, y, hy, rfl, h2⟩ := h'
  rw [ray_eq_iff, sameRay_iff_coord c hS hx hy]
  have h3 : 0 < (c.coord S x * c.coord S y) * (s * s') := by
    calc (0 : ℝ) < s * c.coord S x * (s' * c.coord S y) := mul_pos h1 h2
      _ = _ := by ring
  exact (pos_iff_pos_of_mul_pos h3).2 hs

/-- A ray has the sign of `1` or of `-1`. -/
theorem exists_pos (c : LocalDetChart E F) {S : FredholmOp E F} (hS : S ∈ c.baseSet) (r : Or S) : ∃ s : ℝ, s ≠ 0 ∧ Pos c s S r := by
  induction r using Module.Ray.ind with
  | h x hx => exact ⟨c.coord S x, coord_ne_zero' c hS hx, (pos_ray_iff c _ hS hx).2 (mul_self_pos.2 (coord_ne_zero' c hS hx))⟩

end Rays

/-! ## 2. Orientations along a family -/

variable {B : Type*} [TopologicalSpace B]
variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

/-- **An orientation along a family of Fredholm operators**: rays of `det (f b)`, locally of a constant sign in a chart. -/
def IsOrn (f : B → FredholmOp E F) (o : ∀ b, Or (f b)) : Prop :=
  ∀ b₀, ∃ (c : LocalDetChart E F) (s : ℝ), s ≠ 0 ∧ ∀ᶠ b in 𝓝 b₀, Pos c s (f b) (o b)

/-- An orientation of the line bundle `f^* DET`, read in a chart. -/
theorem exists_pos_of_isLineOrientation (f : C(B, FredholmOp E F)) {o : ∀ b, Or (f b)} (ho : IsLineOrientation ((f : B → FredholmOp E F) *ᵖ (DetFiber (E := E) (F := F))) o) (c : LocalDetChart E F) {b₀ : B}
    (hb : f b₀ ∈ c.baseSet) : ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ b in 𝓝 b₀, Pos c s (f b) (o b) := by
  obtain ⟨U, hU, σ, hσ, hσo⟩ := ho b₀
  obtain ⟨e, -, he, hee⟩ := (proposition_6_5_8 (E := E) (F := F)).2 c
  have h1 : ContinuousOn (fun b => (⟨f b, σ b⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F)))) U := (Pullback.continuous_lift ℝ _ _).comp_continuousOn hσ
  have h2 : ContinuousAt (fun b => (e ⟨f b, σ b⟩).2) b₀ := continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun b => (⟨f b, σ b⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F))))
    (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 (by rw [he]; exact hb)))) (h1.continuousAt hU))
  have h3 : ContinuousAt (fun b => c.coord (f b) (σ b)) b₀ := h2.congr (Eventually.of_forall fun b => by simp only [hee]; rfl)
  obtain ⟨h0, -⟩ := hσo b₀ (mem_of_mem_nhds hU)
  have h4 := coord_ne_zero' c hb h0
  refine ⟨_, h4, ?_⟩
  have h5 : ∀ᶠ b in 𝓝 b₀, 0 < c.coord (f b₀) (σ b₀) * c.coord (f b) (σ b) := (continuousAt_const.mul h3).eventually (lt_mem_nhds (mul_self_pos.2 h4))
  filter_upwards [hU, h5, f.continuous.continuousAt.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds hb)] with b h6 h7 h8
  obtain ⟨hx, hr⟩ := hσo b h6
  exact ⟨h8, σ b, hx, hr, h7⟩

/-- **Orientations along `f` are the orientations of the line bundle `f^* DET`.** -/
theorem isOrn_iff (f : C(B, FredholmOp E F)) (o : ∀ b, Or (f b)) : IsLineOrientation ((f : B → FredholmOp E F) *ᵖ (DetFiber (E := E) (F := F))) o ↔ IsOrn f o := by
  refine ⟨fun ho b₀ => ⟨localDetChartAt (f b₀), exists_pos_of_isLineOrientation f ho _ (mem_baseSet_localDetChartAt _)⟩, fun ho b₀ => ?_⟩
  obtain ⟨c, s, hs, h⟩ := ho b₀
  obtain ⟨e, -, he, hee⟩ := (proposition_6_5_8 (E := E) (F := F)).2 c
  refine ⟨{b | Pos c s (f b) (o b)}, h, fun b => c.coordInv (f b) s, ?_, fun b hb => ?_⟩
  · have hsrc : {b | Pos c s (f b) (o b)} ⊆ (fun b => (⟨f b, c.coordInv (f b) s⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F)))) ⁻¹' e.source := fun b hb => e.mem_source.2 (by rw [he]; exact hb.1)
    have key : ContinuousOn (fun b => (⟨f b, c.coordInv (f b) s⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F)))) {b | Pos c s (f b) (o b)} := by
      refine (e.toOpenPartialHomeomorph.continuousOn_iff_continuousOn_comp_left hsrc).2 ?_
      refine (f.continuous.continuousOn.prodMk (continuousOn_const (c := s))).congr fun b hb => ?_
      refine (hee _).trans (Prod.ext rfl ?_)
      exact c.coord_coordInv hb.1 s
    exact (inducing_pullbackTotalSpaceEmbedding ℝ _ _).continuousOn_iff.2 (continuousOn_id.prodMk key)
  · have h1 : c.coordInv (f b) s ≠ 0 := fun h => hs (by rw [← c.coord_coordInv hb.1 s, h, map_zero])
    refine ⟨h1, pos_unique c (mul_self_pos.2 hs) hb ?_⟩
    exact (pos_ray_iff c s hb.1 h1).2 (by rw [c.coord_coordInv hb.1]; exact mul_self_pos.2 hs)

theorem IsOrn.exists_pos {f : B → FredholmOp E F} (hf : Continuous f) {o : ∀ b, Or (f b)} (ho : IsOrn f o) (c : LocalDetChart E F) {b₀ : B} (hb : f b₀ ∈ c.baseSet) : ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ b in 𝓝 b₀, Pos c s (f b) (o b) :=
  exists_pos_of_isLineOrientation ⟨f, hf⟩ ((isOrn_iff ⟨f, hf⟩ o).2 ho) c hb

/-- The pullback of an orientation along a continuous map. -/
theorem IsOrn.comp {B' : Type*} [TopologicalSpace B'] {f : B → FredholmOp E F} {o : ∀ b, Or (f b)} (ho : IsOrn f o) {g : B' → B} (hg : Continuous g) : IsOrn (fun b => f (g b)) (fun b => o (g b)) := fun b₀ => by
  obtain ⟨c, s, hs, h⟩ := ho (g b₀)
  exact ⟨c, s, hs, hg.continuousAt.eventually h⟩

/-- **Uniqueness**: over a connected space two orientations along `f` agree if they agree at one point. -/
theorem IsOrn.eq_of_eq [PreconnectedSpace B] {f : B → FredholmOp E F} (hf : Continuous f) {o o' : ∀ b, Or (f b)} (ho : IsOrn f o) (ho' : IsOrn f o') (b : B) (h : o b = o' b) (b' : B) : o b' = o' b' := by
  have h1 := (isOrn_iff ⟨f, hf⟩ o).2 ho
  have h2 := (isOrn_iff ⟨f, hf⟩ o').2 ho'
  have := LineOrientation.eq_of_apply_eq (L := ((⟨f, hf⟩ : C(B, FredholmOp E F)) : B → FredholmOp E F) *ᵖ (DetFiber (E := E) (F := F))) (o := ⟨o, h1⟩) (o' := ⟨o', h2⟩) b h
  exact congrFun (congrArg Subtype.val this) b'

/-- The local criterion with a coordinate change: if in charts `c`, `c'` the vector of `det (f' b)` is `g b ≠ 0` times the one of `det (f b)`, `g` continuous, then the orientation is carried over. -/
theorem eventually_pos_of_coord {f : B → FredholmOp E F} {f' : B → FredholmOp E' F'} {o : ∀ b, Or (f b)} (φ : ∀ b, DetFiber (f b) ≃ₗ[ℝ] DetFiber (f' b)) {c : LocalDetChart E F} {c' : LocalDetChart E' F'} {b₀ : B} {g : B → ℝ}
    (hg : ContinuousAt g b₀) (hg0 : g b₀ ≠ 0) (hf' : ∀ᶠ b in 𝓝 b₀, f' b ∈ c'.baseSet) (h : ∀ᶠ b in 𝓝 b₀, ∀ x, c'.coord (f' b) (φ b x) = c.coord (f b) x * g b)
    {s : ℝ} (hs : s ≠ 0) (ho : ∀ᶠ b in 𝓝 b₀, Pos c s (f b) (o b)) : ∃ s' : ℝ, s' ≠ 0 ∧ ∀ᶠ b in 𝓝 b₀, Pos c' s' (f' b) (Module.Ray.map (φ b) (o b)) := by
  refine ⟨s * g b₀, mul_ne_zero hs hg0, ?_⟩
  filter_upwards [hf', h, ho, (continuousAt_const.mul hg).eventually (lt_mem_nhds (mul_self_pos.2 hg0))] with b h1 h2 h3 h4
  obtain ⟨-, x, hx, hr, h5⟩ := h3
  refine ⟨h1, φ b x, (φ b).map_ne_zero_iff.2 hx, by rw [hr]; rfl, ?_⟩
  rw [h2]
  calc (0 : ℝ) < (s * c.coord (f b) x) * (g b₀ * g b) := mul_pos h5 h4
    _ = _ := by ring

/-! ## 3. Conjugation -/

/-- **Conjugation**: for isomorphisms `A`, `Γ` with `f' b ∘ A = Γ ∘ f b`, the rays `det(A, Γ) (o b)` are an orientation along `f'`. -/
theorem IsOrn.conj {f : B → FredholmOp E F} (hf : Continuous f) {f' : B → FredholmOp E' F'} (hf' : Continuous f') (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') (h : ∀ b v, (f' b).1 (A v) = Γ ((f b).1 v)) {o : ∀ b, Or (f b)} (ho : IsOrn f o) :
    IsOrn f' (fun b => Module.Ray.map (conjDetFiber A Γ (h b)) (o b)) := by
  intro b₀
  let c := localDetChartAt (f b₀)
  have hb : f b₀ ∈ c.baseSet := mem_baseSet_localDetChartAt _
  have gP := c.isGoodLeftProj_of_lt (f b₀).1 hb
  have hP' : ∀ y, ((Γ : F →L[ℝ] F') ∘L c.P ∘L (Γ.symm : F' →L[ℝ] F)) (Γ y) = Γ (c.P y) := fun y => by simp
  obtain ⟨c', hc'T, hc'P⟩ := exists_localDetChart_of_proj (f' b₀).2 (gP.conj A Γ hP' (h b₀))
  have hP : ∀ y, c'.P (Γ y) = Γ (c.P y) := by rw [hc'P]; exact hP'
  have hb' : f' b₀ ∈ c'.baseSet := by
    change ‖_ - c'.T‖ < c'.ε
    rw [hc'T, sub_self, norm_zero]
    exact c'.ε_pos
  have hk : finrank ℝ c'.K = finrank ℝ c.K := (c'.kerEquiv _ hb').finrank_eq.trans ((conjKerEquiv A Γ (conj_comp A Γ hP (h b₀))).finrank_eq.symm.trans (c.kerEquiv _ hb).finrank_eq.symm)
  have hl : finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F')) = finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) := (conjCokerEquiv Γ Γ hP).finrank_eq.symm
  obtain ⟨s, hs, hos⟩ := ho.exists_pos hf c hb
  have n1 : ∀ᶠ b in 𝓝 b₀, f b ∈ c.baseSet := hf.continuousAt.preimage_mem_nhds (c.isOpen_baseSet.mem_nhds hb)
  have n2 : ∀ᶠ b in 𝓝 b₀, f' b ∈ c'.baseSet := hf'.continuousAt.preimage_mem_nhds (c'.isOpen_baseSet.mem_nhds hb')
  let g : B → ℝ := fun b => ((Module.finBasis ℝ c'.K).reindex (finCongr hk)).det (fun i => c'.kerProj (A (c.kerMap (f b).1 (Module.finBasis ℝ c.K i)))) *
        (((Module.finBasis ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F'))).reindex (finCongr hl)).det (fun i => conjCokerEquiv Γ Γ hP (Module.finBasis ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) i)))⁻¹
  have hg : ContinuousAt g b₀ := by
    refine ContinuousAt.mul ?_ continuousAt_const
    refine (continuous_basis_det _).continuousAt.comp (continuousAt_pi.2 fun i => c'.kerProj.continuous.continuousAt.comp (A.continuous.continuousAt.comp ?_))
    exact ((c.continuousAt_kerMap (f b₀).1 hb).comp (f := fun b => (f b).1) (continuous_subtype_val.comp hf).continuousAt).clm_apply continuousAt_const
  have hgc : ∀ b, f b ∈ c.baseSet → f' b ∈ c'.baseSet → c'.coord (f' b) (conjDetFiber A Γ (h b) (c.coordInv (f b) 1)) = g b := fun b h1 h2 => coord_conjDet_coordInv A Γ c c' hP hk hl (h b) h1 h2
  have hg0 : g b₀ ≠ 0 := by
    rw [← hgc b₀ hb hb']
    refine coord_ne_zero' c' hb' ((LinearEquiv.map_ne_zero_iff _).2 fun h0 => one_ne_zero (α := ℝ) ?_)
    rw [← c.coord_coordInv hb 1, h0, map_zero]
  obtain ⟨s', hs', hp⟩ := eventually_pos_of_coord (fun b => conjDetFiber A Γ (h b)) (c := c) (c' := c') hg hg0 n2 (by
    filter_upwards [n1, n2] with b h1 h2 x
    rw [← hgc b h1 h2]
    exact coord_conjDetFiber A Γ c c' (h b) h1 x) hs hos
  exact ⟨c', s', hs', hp⟩

end SFT.Orientation
