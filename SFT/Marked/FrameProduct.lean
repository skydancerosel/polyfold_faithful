import SFT.Marked.LocalSheetProduct
import SFT.Marked.SheetBranches
import SFT.Marked.FloorOrientation

/-!
# The oriented tangent space of a sheet which is carried to a product

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 9.3.10 and Section 9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 18.4.

* `Sheet.posFrames_eq_of_frame`: two oriented sheets with the same tangent space at a common point have the same oriented tangent space if they agree on one frame.
* **`IsSheetMap.image_frames_eq`**: let `(τ₀, τ₁)` carry the oriented tangent space of `N` at `a` to `s` times the product of those of `M` and `M'` (`IsOrientedProduct`). Then in the charts the positive frames of the image of `N` are
  those of the product of the images, with the sign `s`. The dimension `0` is allowed for `M` and `M'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid Polyfold.SBLocalization

noncomputable section

universe u

namespace SFT

namespace Sheet

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m p q : ℕ}

/-! ## 1. Comparison of two sheets -/

/-- The tangent spaces of `S` at `φ(u)` and of `S₀` at `φ₀(u₀)` agree, and `t = ±1` is the sign of the two orientations. -/
def Cmp (S S₀ : Sheet E m) (u u₀ : Par m) (t : ℝ) : Prop := ∃ M : Par m →L[ℝ] Par m, S.dφ u = (S₀.dφ u₀).comp M ∧ 0 < t * (S.sgn u * S₀.sgn u₀) * M.det

theorem sgn_mul_self (S : Sheet E m) {u : Par m} (hu : u ∈ S.dom) : S.sgn u * S.sgn u = 1 := by rcases S.sgn_eq u hu with h | h <;> rw [h] <;> norm_num

theorem exists_cmp {S S₀ : Sheet E m} {u u₀ : Par m} (hu : u ∈ S.dom) (hu₀ : u₀ ∈ S₀.dom) (hi : Function.Injective (S.dφ u)) (hi₀ : Function.Injective (S₀.dφ u₀))
    (h : LinearMap.range (S.dφ u : Par m →ₗ[ℝ] E) = LinearMap.range (S₀.dφ u₀ : Par m →ₗ[ℝ] E)) : S.Cmp S₀ u u₀ 1 ∨ S.Cmp S₀ u u₀ (-1) := by
  obtain ⟨p, hp⟩ := exists_clm_leftInverse _ hi₀
  let M := p.comp (S.dφ u)
  have hM : S.dφ u = (S₀.dφ u₀).comp M := ContinuousLinearMap.ext fun x => by
    obtain ⟨x', hx'⟩ := h.le ⟨x, rfl⟩
    have h1 : p (S₀.dφ u₀ x') = x' := congrArg (fun L : Par m →L[ℝ] Par m => L x') hp
    change S.dφ u x = S₀.dφ u₀ (p (S.dφ u x))
    change S₀.dφ u₀ x' = S.dφ u x at hx'
    rw [← hx', h1]
  have hd : M.det ≠ 0 := by
    have h1 : Function.Injective (M : Par m →ₗ[ℝ] Par m) := fun x y hxy => hi (by rw [hM]; exact congrArg (S₀.dφ u₀) hxy)
    exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h1))).ne_zero
  rcases lt_or_gt_of_ne hd with h1 | h1 <;> rcases S.sgn_eq u hu with h2 | h2 <;> rcases S₀.sgn_eq u₀ hu₀ with h3 | h3
  all_goals first
    | exact Or.inl ⟨M, hM, by rw [h2, h3]; linarith⟩
    | exact Or.inr ⟨M, hM, by rw [h2, h3]; linarith⟩

/-- Sheets with the comparison sign `t` have the positive frames of `t · S₀`. -/
theorem Cmp.posFrames_eq {S S₀ : Sheet E m} {u u₀ : Par m} (hu : u ∈ S.dom) (hu₀ : u₀ ∈ S₀.dom) (hy : S.φ u = S₀.φ u₀) {t : ℝ} (ht : t = 1 ∨ t = -1) (h : S.Cmp S₀ u u₀ t) :
    S.posFrames (S.φ u) = (S₀.signed ht).posFrames (S.φ u) := by
  obtain ⟨M, hM, hd⟩ := h
  have hM0 : M.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd; exact lt_irrefl _ hd
  let B := M.toContinuousLinearEquivOfDetNeZero hM0
  have hBB : ∀ w, M (B.symm w) = w := B.apply_symm_apply
  have hs := S.sgn_mul_self hu
  have hs₀ := S₀.sgn_mul_self hu₀
  ext v
  constructor
  · rintro ⟨w, hw, hwu, L, hL, rfl⟩
    obtain rfl := S.injOn_φ hw hu hwu
    refine ⟨u₀, hu₀, hy.symm, M.comp L, ?_, funext fun i => by rw [hM]; rfl⟩
    change 0 < t * S₀.sgn u₀ * _
    rw [show (M.comp L).det = M.det * L.det from LinearMap.det_comp _ _]
    calc (0 : ℝ) < t * (S.sgn w * S₀.sgn u₀) * M.det * (S.sgn w * L.det) := mul_pos hd hL
      _ = (S.sgn w * S.sgn w) * (t * S₀.sgn u₀ * (M.det * L.det)) := by ring
      _ = _ := by rw [hs, one_mul]
  · rintro ⟨w, hw, hwu, L, hL, rfl⟩
    obtain rfl := S₀.injOn_φ hw hu₀ (hwu.trans hy)
    change 0 < t * S₀.sgn w * L.det at hL
    let L' : Par m →L[ℝ] Par m := (B.symm : Par m →L[ℝ] Par m).comp L
    have h1 : M.det * L'.det = L.det := by
      have h5 : (M : Par m →ₗ[ℝ] Par m) ∘ₗ (L' : Par m →ₗ[ℝ] Par m) = (L : Par m →ₗ[ℝ] Par m) := LinearMap.ext fun w => hBB (L w)
      exact (LinearMap.det_comp _ _).symm.trans (congrArg LinearMap.det h5)
    refine ⟨u, hu, rfl, L', ?_, funext fun i => ?_⟩
    · refine pos_of_sq_mul_pos (r := t * S₀.sgn w * M.det) ?_
      calc (0 : ℝ) < t * (S.sgn u * S₀.sgn w) * M.det * (t * S₀.sgn w * L.det) := mul_pos hd hL
        _ = _ := by rw [← h1]; ring
    · rw [hM]; exact congrArg (S₀.dφ w) (hBB _).symm

theorem signed_one_posFrames (S : Sheet E m) (y : E) : (S.signed (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).posFrames y = S.posFrames y := by
  ext v
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun L' => and_congr_left' ?_
  change 0 < 1 * S.sgn w * _ ↔ _
  rw [one_mul]

/-- The frame `dφ(L e)` is positive if and only if `sgn · det L > 0`. -/
theorem mem_posFrames_iff {S : Sheet E m} {u : Par m} (hu : u ∈ S.dom) (hi : Function.Injective (S.dφ u)) (L : Par m →L[ℝ] Par m) : (fun i => S.dφ u (L (parBasis m i))) ∈ S.posFrames (S.φ u) ↔ 0 < S.sgn u * L.det := by
  constructor
  · rintro ⟨w, hw, hwu, L', hL', hb'⟩
    obtain rfl := S.injOn_φ hw hu hwu
    have h2 : L = L' := ContinuousLinearMap.coe_injective ((parBasis m).ext fun i => hi (congrFun hb' i))
    rw [h2]; exact hL'
  · exact fun h1 => ⟨u, hu, rfl, L, h1, rfl⟩

/-- If two sheets have the same tangent space at a common point and agree on one frame, their oriented tangent spaces are equal. -/
theorem posFrames_eq_of_frame {S S₀ : Sheet E m} {u u₀ : Par m} (hu : u ∈ S.dom) (hu₀ : u₀ ∈ S₀.dom) (hy : S.φ u = S₀.φ u₀) (hi : Function.Injective (S.dφ u)) (hi₀ : Function.Injective (S₀.dφ u₀))
    (h : LinearMap.range (S.dφ u : Par m →ₗ[ℝ] E) = LinearMap.range (S₀.dφ u₀ : Par m →ₗ[ℝ] E)) (hbb : S₀.frame u₀ ∈ S.posFrames (S.φ u) ↔ 0 < S₀.sgn u₀) : S.posFrames (S.φ u) = S₀.posFrames (S.φ u) := by
  have key : ∀ {t : ℝ} (ht : t = 1 ∨ t = -1), S₀.frame u₀ ∈ (S₀.signed ht).posFrames (S.φ u) ↔ 0 < t * S₀.sgn u₀ := fun {t} ht => by
    have h1 := mem_posFrames_iff (S := S₀.signed ht) hu₀ hi₀ (ContinuousLinearMap.id ℝ _)
    rw [show (ContinuousLinearMap.id ℝ (Par m)).det = 1 from LinearMap.det_id, mul_one] at h1
    rw [hy]; exact h1
  rcases exists_cmp hu hu₀ hi hi₀ h with hc | hc
  · exact (hc.posFrames_eq hu hu₀ hy (Or.inl rfl)).trans (signed_one_posFrames _ _)
  · exfalso
    rw [hc.posFrames_eq hu hu₀ hy (Or.inr rfl), key] at hbb
    rcases S₀.sgn_eq u₀ hu₀ with h1 | h1 <;> rw [h1] at hbb <;> norm_num at hbb

theorem dφ_prod_join (S : Sheet E p) (S' : Sheet E' q) (u : Par p) (u' : Par q) (w : Par (p + q)) : (S.prod S').dφ (joinP p q (u, u')) w = (S.dφ u (fstP p q w), S'.dφ u' (sndP p q w)) := by
  change (S.dφ (fstP p q (joinP p q (u, u'))) (fstP p q w), S'.dφ (sndP p q (joinP p q (u, u'))) (sndP p q w)) = _
  rw [fstP_joinP, sndP_joinP]

theorem injective_dφ_prod {S : Sheet E p} {S' : Sheet E' q} {u : Par p} {u' : Par q} (h : Function.Injective (S.dφ u)) (h' : Function.Injective (S'.dφ u')) : Function.Injective ((S.prod S').dφ (joinP p q (u, u'))) := by
  intro w w' hw
  rw [dφ_prod_join, dφ_prod_join] at hw
  rw [← joinP_split w, ← joinP_split w', h (Prod.mk.inj hw).1, h' (Prod.mk.inj hw).2]

end Sheet

/-! ## 2. The product of oriented tangent spaces in the charts -/

section Product

variable {X Y Y' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {p q n : ℕ}

theorem IsSheetMap.injective_dφ_imageSheet {N : Set X} {c : P.GraphChart n N} {F : X → G} {T : P.TangentSpace → G} (h : IsSheetMap c F T) (g : X → P.OrTangent) {a : X} (ha : a ∈ N) : Function.Injective ((h.imageSheet g).dφ (c.coord a)) := by
  rw [h.dφ_imageSheet g ha]; exact h.injective_deriv ha

/-- The tangent space of the image sheet is the image of the tangent space. -/
theorem IsSheetMap.mem_range_iff {N : Set X} {c : P.GraphChart n N} {F : X → G} {T : P.TangentSpace → G} (h : IsSheetMap c F T) (g : X → P.OrTangent) {a : X} (ha : a ∈ N) (v : G) :
    v ∈ LinearMap.range ((h.imageSheet g).dφ (c.coord a) : Par n →ₗ[ℝ] G) ↔ ∃ α ∈ P.submanifoldTangent N a, T α = v := by
  rw [h.dφ_imageSheet g ha]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨α, hα, h1⟩ := (c.range_L a ha ▸ mem_range_self w : c.L a w ∈ P.chartTangent c.isChart N a)
    exact ⟨α, hα, (h.T_eq ha α hα.1).trans (congrArg _ h1)⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨w, hw⟩ := (c.range_L a ha ▸ ⟨α, hα, rfl⟩ : chartVec c.isChart α ∈ range (c.L a))
    exact ⟨w, (congrArg _ hw).trans (h.T_eq ha α hα.1).symm⟩

/-- `T` is linear on the tangent spaces: there is a linear map `T_x : T_xX → G` with `T(α) = T_x(α)`, if `x` lies on the sheet. -/
theorem IsSheetMap.exists_linear {N : Set X} {c : P.GraphChart n N} {F : X → G} {T : P.TangentSpace → G} (h : IsSheetMap c F T) {x : P.Level 1} (hx : P.levelVal 1 x ∈ N) : ∃ D : P.tangentFiber x →ₗ[ℝ] G, ∀ α, T α.1 = D α :=
  ⟨(h.D _ hx : c.φ.model.E 0 →ₗ[ℝ] G) ∘ₗ fiberCoord c.isChart (c.subset_source hx), fun α => h.T_eq hx α.1 (congrArg _ α.2)⟩

/-- **The oriented tangent space of a sheet which is carried to a product.** `(τ₀, τ₁)` carries the oriented tangent space of `(N, o)` at `x` to `s` times the product of those of `(M, o_M)` at `x₀` and of `(M', o_{M'})` at `x₁`. Then this holds for the images in the
charts. The tangent map `T` of the parameters of `N` is `(Tψ ∘ τ₀, Tψ' ∘ τ₁)`. -/
theorem IsSheetMap.image_frames_eq {N M M' : Set X} {c : P.GraphChart (p + q) N} {cM : P.GraphChart p M} {cM' : P.GraphChart q M'} {f f' : X → X} {ψ : X → G} {ψ' : X → G'} {T : P.TangentSpace → G × G'} {Tψ : P.TangentSpace → G} {Tψ' : P.TangentSpace → G'}
    (h : IsSheetMap c (fun a => (ψ (f a), ψ' (f' a))) T) (hM : IsSheetMap cM ψ Tψ) (hM' : IsSheetMap cM' ψ' Tψ') (o : P.SubmanifoldOrientation N (p + q)) (oM : P.SubmanifoldOrientation M p) (oM' : P.SubmanifoldOrientation M' q)
    {x x₀ x₁ : P.Level 1} (h₀ : f (P.levelVal 1 x) = P.levelVal 1 x₀) (h₁ : f' (P.levelVal 1 x) = P.levelVal 1 x₁) (hx : P.levelVal 1 x ∈ N) (hx₀ : P.levelVal 1 x₀ ∈ M) (hx₁ : P.levelVal 1 x₁ ∈ M')
    {τ₀ : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₀} {τ₁ : P.tangentFiber x →ₗ[ℝ] P.tangentFiber x₁} (hT : ∀ α : P.tangentFiber x, T α.1 = (Tψ (τ₀ α).1, Tψ' (τ₁ α).1))
    {V : Submodule ℝ (P.tangentFiber x)} {V₀ : Submodule ℝ (P.tangentFiber x₀)} {V₁ : Submodule ℝ (P.tangentFiber x₁)} {s : ℚ} (hs : (s : ℝ) = 1 ∨ (s : ℝ) = -1)
    (hp : IsOrientedProduct τ₀ τ₁ V V₀ V₁ (o.tangent (P.levelVal 1 x)) (oM.tangent (P.levelVal 1 x₀)) (oM'.tangent (P.levelVal 1 x₁)) s) (hmap : ∀ α ∈ V, τ₀ α ∈ V₀ ∧ τ₁ α ∈ V₁) :
    (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' o.frames (P.levelVal 1 x) =
      prodFrames (s : ℝ) ((fun (v : Fin p → P.TangentSpace) l => Tψ (v l)) '' oM.frames (P.levelVal 1 x₀)) ((fun (v : Fin q → P.TangentSpace) l => Tψ' (v l)) '' oM'.frames (P.levelVal 1 x₁)) := by
  classical
  obtain ⟨D, hD⟩ := hM.exists_linear hx₀
  obtain ⟨D', hD'⟩ := hM'.exists_linear hx₁
  have hV : ∀ α, α ∈ P.submanifoldTangent N (P.levelVal 1 x) ↔ ∃ β ∈ V, β.1 = α := fun α => Set.ext_iff.1 hp.carrier α
  have hV₀ : ∀ α, α ∈ P.submanifoldTangent M (P.levelVal 1 x₀) ↔ ∃ β ∈ V₀, β.1 = α := fun α => Set.ext_iff.1 hp.carrier₀ α
  have hV₁ : ∀ α, α ∈ P.submanifoldTangent M' (P.levelVal 1 x₁) ↔ ∃ β ∈ V₁, β.1 = α := fun α => Set.ext_iff.1 hp.carrier₁ α
  let S := h.imageSheet o.tangent
  let SM := hM.imageSheet oM.tangent
  let SM' := hM'.imageSheet oM'.tangent
  let S₀ := (SM.prod SM').signed hs
  let u := c.coord (P.levelVal 1 x)
  let u₀ := joinP p q (cM.coord (P.levelVal 1 x₀), cM'.coord (P.levelVal 1 x₁))
  have hu : u ∈ S.dom := c.coord_mem_dom hx
  have hu₀ : u₀ ∈ S₀.dom := ⟨by change fstP p q u₀ ∈ SM.dom; rw [Sheet.fstP_joinP]; exact cM.coord_mem_dom hx₀, by change sndP p q u₀ ∈ SM'.dom; rw [Sheet.sndP_joinP]; exact cM'.coord_mem_dom hx₁⟩
  have hφ : S.φ u = (ψ (P.levelVal 1 x₀), ψ' (P.levelVal 1 x₁)) := (h.φ_imageSheet _ hx).trans (by rw [h₀, h₁])
  have hφ₀ : S₀.φ u₀ = (ψ (P.levelVal 1 x₀), ψ' (P.levelVal 1 x₁)) :=
    Prod.ext ((congrArg SM.φ (Sheet.fstP_joinP _ _)).trans (hM.φ_imageSheet _ hx₀)) ((congrArg SM'.φ (Sheet.sndP_joinP _ _)).trans (hM'.φ_imageSheet _ hx₁))
  have hi : Function.Injective (S.dφ u) := h.injective_dφ_imageSheet _ hx
  have hi₀ : Function.Injective (S₀.dφ u₀) := Sheet.injective_dφ_prod (hM.injective_dφ_imageSheet _ hx₀) (hM'.injective_dφ_imageSheet _ hx₁)
  -- the tangent spaces agree
  have hrange : LinearMap.range (S.dφ u : Par (p + q) →ₗ[ℝ] G × G') = LinearMap.range (S₀.dφ u₀ : Par (p + q) →ₗ[ℝ] G × G') := by
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) ((LinearMap.finrank_range_of_inj hi).trans (LinearMap.finrank_range_of_inj hi₀).symm)
    obtain ⟨α, hα, rfl⟩ := (h.mem_range_iff _ hx v).1 hv
    obtain ⟨β, hβ, rfl⟩ := (hV α).1 hα
    obtain ⟨w, hw⟩ := (hM.mem_range_iff oM.tangent hx₀ (Tψ (τ₀ β).1)).2 ⟨_, (hV₀ _).2 ⟨_, (hmap β hβ).1, rfl⟩, rfl⟩
    obtain ⟨w', hw'⟩ := (hM'.mem_range_iff oM'.tangent hx₁ (Tψ' (τ₁ β).1)).2 ⟨_, (hV₁ _).2 ⟨_, (hmap β hβ).2, rfl⟩, rfl⟩
    refine ⟨joinP p q (w, w'), (Sheet.dφ_prod_join SM SM' _ _ _).trans ?_⟩
    rw [Sheet.fstP_joinP, Sheet.sndP_joinP, hT]
    exact Prod.ext hw hw'
  -- the frames of the graph charts
  choose a₀ ha₀ using fun i => (hV₀ _).1 (cM.tvec_mem hx₀ i)
  choose a₁ ha₁ using fun i => (hV₁ _).1 (cM'.tvec_mem hx₁ i)
  have e₀ : ∀ i, D (a₀ i) = SM.dφ (cM.coord (P.levelVal 1 x₀)) (parBasis p i) := fun i => ((hD _).symm.trans (congrArg Tψ (ha₀ i).2)).trans (congrFun (hM.frame_imageSheet oM.tangent hx₀) i).symm
  have e₁ : ∀ i, D' (a₁ i) = SM'.dφ (cM'.coord (P.levelVal 1 x₁)) (parBasis q i) := fun i => ((hD' _).symm.trans (congrArg Tψ' (ha₁ i).2)).trans (congrFun (hM'.frame_imageSheet oM'.tangent hx₁) i).symm
  let b₀ : Fin p → V₀ := fun i => ⟨a₀ i, (ha₀ i).1⟩
  let b₁ : Fin q → V₁ := fun i => ⟨a₁ i, (ha₁ i).1⟩
  have hb₀ : LinearIndependent ℝ b₀ := LinearIndependent.of_comp (D ∘ₗ V₀.subtype) (by
    rw [show (D ∘ₗ V₀.subtype) ∘ b₀ = (SM.dφ (cM.coord (P.levelVal 1 x₀)) : Par p →ₗ[ℝ] G) ∘ parBasis p from funext e₀]
    exact (parBasis p).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hM.injective_dφ_imageSheet _ hx₀)))
  have hb₁ : LinearIndependent ℝ b₁ := LinearIndependent.of_comp (D' ∘ₗ V₁.subtype) (by
    rw [show (D' ∘ₗ V₁.subtype) ∘ b₁ = (SM'.dφ (cM'.coord (P.levelVal 1 x₁)) : Par q →ₗ[ℝ] G') ∘ parBasis q from funext e₁]
    exact (parBasis q).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hM'.injective_dφ_imageSheet _ hx₁)))
  have hinj₀ : ∀ β ∈ V₀, ∀ β' ∈ V₀, D β = D β' → β = β' := fun β hβ β' hβ' hbb => Subtype.ext (hM.inj _ hx₀ ((hV₀ _).2 ⟨β, hβ, rfl⟩) ((hV₀ _).2 ⟨β', hβ', rfl⟩) ((hD _).trans (hbb.trans (hD _).symm)))
  have hinj₁ : ∀ β ∈ V₁, ∀ β' ∈ V₁, D' β = D' β' → β = β' := fun β hβ β' hβ' hbb => Subtype.ext (hM'.inj _ hx₁ ((hV₁ _).2 ⟨β, hβ, rfl⟩) ((hV₁ _).2 ⟨β', hβ', rfl⟩) ((hD' _).trans (hbb.trans (hD' _).symm)))
  -- the lifts
  have hlift : ∀ β₀ ∈ V₀, ∀ β₁ ∈ V₁, ∃ v ∈ V, τ₀ v = β₀ ∧ τ₁ v = β₁ := fun β₀ hβ₀ β₁ hβ₁ => by
    obtain ⟨w, hw⟩ := (hM.mem_range_iff oM.tangent hx₀ (Tψ β₀.1)).2 ⟨_, (hV₀ _).2 ⟨_, hβ₀, rfl⟩, rfl⟩
    obtain ⟨w', hw'⟩ := (hM'.mem_range_iff oM'.tangent hx₁ (Tψ' β₁.1)).2 ⟨_, (hV₁ _).2 ⟨_, hβ₁, rfl⟩, rfl⟩
    have h2 : (Tψ β₀.1, Tψ' β₁.1) ∈ LinearMap.range (S₀.dφ u₀ : Par (p + q) →ₗ[ℝ] G × G') := by
      refine ⟨joinP p q (w, w'), (Sheet.dφ_prod_join SM SM' _ _ _).trans ?_⟩
      rw [Sheet.fstP_joinP, Sheet.sndP_joinP]
      exact Prod.ext hw hw'
    obtain ⟨α, hα, h3⟩ := (h.mem_range_iff o.tangent hx _).1 (hrange.ge h2)
    obtain ⟨β, hβ, rfl⟩ := (hV α).1 hα
    rw [hT, hD, hD', hD, hD'] at h3
    exact ⟨β, hβ, hinj₀ _ (hmap β hβ).1 _ hβ₀ (Prod.mk.inj h3).1, hinj₁ _ (hmap β hβ).2 _ hβ₁ (Prod.mk.inj h3).2⟩
  choose v hvV hv using fun i => hlift (a₀ i) (ha₀ i).1 0 (Submodule.zero_mem _)
  choose w hwV hw using fun i => hlift 0 (Submodule.zero_mem _) (a₁ i) (ha₁ i).1
  have hsign := hp.sign b₀ b₁ hb₀ hb₁ rfl rfl (fun i => ⟨v i, hvV i⟩) (fun i => ⟨w i, hwV i⟩) hv hw
  set fr : Fin (p + q) → P.TangentSpace := Fin.append (fun i => (v i).1) fun i => (w i).1 with hfr
  have s1 : frameSign (o.tangent (P.levelVal 1 x)) fr = if fr ∈ o.frames (P.levelVal 1 x) then 1 else -1 := frameSign_mk _ _ _
  have s2 : ((frameSign (oM.tangent (P.levelVal 1 x₀)) fun i => (b₀ i).1.1 : ℚ) : ℝ) = SM.sgn (cM.coord (P.levelVal 1 x₀)) := by
    refine Eq.trans ?_ ((hM.sgn_imageSheet oM.tangent hx₀).trans (cM.frameSgn_tangent oM _)).symm
    rw [show (fun i => (b₀ i).1.1) = cM.tvec (P.levelVal 1 x₀) from funext fun i => (ha₀ i).2]
    refine (congrArg _ (frameSign_mk _ _ _)).trans ?_
    split_ifs <;> norm_num
  have s3 : ((frameSign (oM'.tangent (P.levelVal 1 x₁)) fun i => (b₁ i).1.1 : ℚ) : ℝ) = SM'.sgn (cM'.coord (P.levelVal 1 x₁)) := by
    refine Eq.trans ?_ ((hM'.sgn_imageSheet oM'.tangent hx₁).trans (cM'.frameSgn_tangent oM' _)).symm
    rw [show (fun i => (b₁ i).1.1) = cM'.tvec (P.levelVal 1 x₁) from funext fun i => (ha₁ i).2]
    refine (congrArg _ (frameSign_mk _ _ _)).trans ?_
    split_ifs <;> norm_num
  have hsgn : S₀.sgn u₀ = (frameSign (o.tangent (P.levelVal 1 x)) fr : ℝ) := by
    have h2 : S₀.sgn u₀ = s * (SM.sgn (cM.coord (P.levelVal 1 x₀)) * SM'.sgn (cM'.coord (P.levelVal 1 x₁))) := by
      change (s : ℝ) * (SM.sgn (fstP p q u₀) * SM'.sgn (sndP p q u₀)) = _
      rw [Sheet.fstP_joinP, Sheet.sndP_joinP]
    rw [h2, ← s2, ← s3]
    exact_mod_cast hsign.symm
  have hframe : S₀.frame u₀ = fun l => T (fr l) := by
    funext l
    refine (congrFun (Sheet.frame_prod SM SM' u₀) l).trans ?_
    rw [Sheet.fstP_joinP, Sheet.sndP_joinP]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [hfr, Fin.append_left, Fin.append_left, hT, (hv i).1, (hv i).2, hD, hD', map_zero, e₀]; rfl
    · rw [hfr, Fin.append_right, Fin.append_right, hT, (hw i).1, (hw i).2, hD, hD', map_zero, e₁]; rfl
  have hpos : S.posFrames (S.φ u) = (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' o.frames (P.levelVal 1 x) := (congrArg _ (h.φ_imageSheet _ hx)).trans (h.posFrames_imageSheet o hx)
  have hfrT : ∀ l, fr l ∈ P.submanifoldTangent N (P.levelVal 1 x) := fun l => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [hfr, Fin.append_left]; exact (hV _).2 ⟨_, hvV i, rfl⟩
    · rw [hfr, Fin.append_right]; exact (hV _).2 ⟨_, hwV i, rfl⟩
  have key := Sheet.posFrames_eq_of_frame hu hu₀ (hφ.trans hφ₀.symm) hi hi₀ hrange (by
    rw [hpos, hframe, hsgn, s1]
    have h2 : (fun l => T (fr l)) ∈ (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' o.frames (P.levelVal 1 x) ↔ fr ∈ o.frames (P.levelVal 1 x) := by
      refine ⟨fun ⟨g, hg, hgf⟩ => ?_, fun hf => ⟨fr, hf, rfl⟩⟩
      have h3 : g = fr := funext fun l => h.inj _ hx ((o.isOrientedAt _ hx).mem_carrier hg l) (hfrT l) (congrFun hgf l)
      exact h3 ▸ hg
    rw [h2]
    split_ifs with hf <;> simp [hf])
  rw [← hpos, key, hφ]
  refine (Sheet.posFrames_signed_prod SM SM' hs (hM.carrier_imageSheet oM.tangent ▸ mem_image_of_mem ψ hx₀) (hM'.carrier_imageSheet oM'.tangent ▸ mem_image_of_mem ψ' hx₁)).trans ?_
  rw [hM.posFrames_imageSheet oM hx₀, hM'.posFrames_imageSheet oM' hx₁]

end Product

end SFT
