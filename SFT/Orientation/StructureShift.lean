import SFT.Orientation.SurfaceIso
import SFT.Building.FormTransfer

/-!
# The orientation of an operator on a surface and the complex structure of the surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientations are continuous in the complex structure); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

`κ` is a second complex structure on the surface `X`, equal to `j` on a neighbourhood `N` of the punctures and nodal points, with `χ = ½ (1 - j κ)` injective. `B`, `B'` is the same bundle over `(X, j)` and `(X, κ)`, and the terms of order zero are `A` and `A ∘ χ`.

* `Shifted κ N B B' A A'`: this situation. `Shifted.secI`: the sections are the same; `Shifted.formI`: `ξ ↦ ξ ∘ χ` on the forms.
* `Shifted.frame`, `Shifted.endCut`, `Shifted.endMaps`, `Shifted.frames`, `Shifted.cuts`: the frames, restricted to `N`, and the cut-off functions with support in `N` are frames and cut-off functions for `κ`, with the same loops.
* `Shifted.term`: the terms with the loop `0` at some of the punctures correspond to each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {κ : AlmostComplexStructure E2 X.S} {N : Set X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {B' : (W.withJ κ).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : (X.withJ κ).S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}

/-- **The same bundle and the same term for two complex structures** `j` and `κ`, which agree on the neighbourhood `N` of the points of `W`. -/
structure Shifted (κ : AlmostComplexStructure E2 X.S) (N : Set X.S) (B : W.EndBundle F) (B' : (W.withJ κ).EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (A' : (X.withJ κ).S → F →L[ℝ] E2 →L[ℝ] F) : Prop where
  isOpen : IsOpen N
  sub : W.pts ⊆ N
  eq : ∀ z ∈ N, κ.J z = X.j.J z
  inj : ∀ y, Injective (shiftJ X.j κ y)
  P : ∀ y : X.S, y ∉ W.pts → B'.P y = B.P y
  K : ∀ y : X.S, y ∉ W.pts → B'.K y = B.K y
  A : ∀ y : X.S, y ∉ W.pts → ∀ v w, A' y v w = A y v (shiftJ X.j κ y w)

/-- The situation occurs: for `κ = j` one has `χ = 1`. -/
theorem shifted_refl (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) : Shifted X.j univ B B A A :=
  ⟨isOpen_univ, subset_univ _, fun _ _ => rfl, fun y v w h => by rwa [shiftJ_eq_id rfl, shiftJ_eq_id rfl] at h, fun _ _ => rfl, fun _ _ => rfl, fun y _ v w => by rw [shiftJ_eq_id rfl]⟩

namespace Shifted

variable (a : Shifted κ N B B' A A') (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ)

include a in
lemma near {x : X.S} (hx : x ∈ W.pts) : ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z := by
  filter_upwards [a.isOpen.mem_nhds (a.sub hx)] with z hz using a.eq z hz

/-! ## 1. Sections and forms -/

/-- The maps of level `m` do not depend on the complex structure. -/
theorem maps_mem (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) {f : X.S → F} : f ∈ (W.withJ κ).maps F ℓ hℓ m ↔ f ∈ W.maps F ℓ hℓ m := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_maps.1 h
    refine mem_maps.2 ⟨h1, h2, h3, fun x hx => ?_, h5⟩
    obtain ⟨φ', hφ', h6⟩ := h4 x hx
    obtain ⟨φ, k1, k2, -⟩ := exists_restr_holChart (κ₂ := X.j) hφ' (hκ x hx)
    refine ⟨φ, k1, ?_⟩
    have e : X.polar φ = (X.withJ κ).polar φ' := funext fun p => congrFun k2 _
    rw [e]; exact h6
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_maps.1 h
    refine mem_maps.2 ⟨h1, h2, h3, fun (x : X.S) hx => ?_, h5⟩
    obtain ⟨φ', hφ', h6⟩ := h4 x hx
    obtain ⟨φ, k1, k2, -⟩ := exists_restr_holChart (X := X) (κ₁ := X.j) (κ₂ := κ) hφ' ((hκ x hx).mono fun _ h => h.symm)
    refine ⟨φ, k1, ?_⟩
    have e : (X.withJ κ).polar φ = X.polar φ' := funext fun p => congrFun k2 _
    rw [e]; exact h6

include a in
theorem mem_secs {f : X.S → F} : f ∈ B'.secs ℓ hℓ m ↔ f ∈ B.secs ℓ hℓ m := by
  refine and_congr (maps_mem hℓ fun x hx => a.near hx) (forall₂_congr fun y hy => ?_)
  rw [a.P y hy]

include a in
theorem exists_secI (m : ℕ) : ∃ S : (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB' ℓ hℓ) m, ∀ v (y : X.S), sev hB' hℓ m y (S v) = sev hB hℓ m y v :=
  CylEnd.exists_equiv (Y := X.S) (fun y => sev hB hℓ m y) (fun y => sev hB' hℓ m y) (fun _ _ h => sev_inj hB h) (fun _ _ h => sev_inj hB' h)
    (fun v => exists_sec hB' ((a.mem_secs hℓ).2 (sev_mem hB v))) fun v => exists_sec hB ((a.mem_secs hℓ).1 (sev_mem hB' v))

/-- **The sections are the same.** -/
def secI (m : ℕ) : (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB' ℓ hℓ) m := (a.exists_secI hB hB' hℓ m).choose

lemma secI_apply (v : (sec hB ℓ hℓ) m) (y : X.S) : sev hB' hℓ m y (a.secI hB hB' hℓ m v) = sev hB hℓ m y v := (a.exists_secI hB hB' hℓ m).choose_spec v y

include a in
theorem mem_forms {ξ : X.S → E2 →L[ℝ] F} (hξ : ξ ∈ B.forms ℓ m) : (fun y => ξ y ∘L shiftJ X.j κ y) ∈ B'.forms ℓ m := by
  refine ⟨⟨fun (y : X.S) (hy : y ∉ W.pts) v => ?_, fun (y : X.S) hy => ?_⟩, fun (x : X.S) (hx : x ∈ W.pts) => ?_, fun (y : X.S) (hy : y ∉ W.pts) => ?_⟩
  · change ξ y (shiftJ X.j κ y (κ.J y v)) = -B'.K y (ξ y (shiftJ X.j κ y v))
    rw [shiftJ_comp, a.K y hy]; exact hξ.1.anti y hy _
  · rw [hξ.1.zero y hy, ContinuousLinearMap.zero_comp]
  · obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart x
    refine ⟨φ', hφ', ?_⟩
    obtain ⟨φ, h1, h2, h3⟩ := exists_restr_holChart (κ₂ := X.j) hφ' (a.near hx)
    have hφ : X.IsHolChart φ x := h1
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (a.near hx)
    refine (forms_end hξ hx hφ).congr (s₁ := s) fun p hp => ?_
    have h4 : X.polar φ p = X.polar φ' p := congrFun h2 _
    have h6 := (hs p hp).2
    rw [h4] at h6
    change _ = ξ (X.polar φ' p) (shiftJ X.j κ (X.polar φ' p) (X.ds φ' (X.polar φ' p)))
    rw [shiftJ_eq_id h6, h4, ds_congr h2 h3]
  · obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart y
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have hn : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source := Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (φ'.open_source.mem_nhds hφ'.1)
    refine ⟨φ', hφ', NodedSurface.hloc_congr (X := X) (forms_hloc hξ hy hφ hφ.1 (c := fun z => chiFactor κ φ φ' z)
      (hn.mono fun z hz => chiFactor_smooth hφ hφ' hz.1 hz.2)) ?_⟩
    filter_upwards [hn] with z hz
    change _ = ξ z (shiftJ X.j κ z (X.vec φ' z 1))
    rw [shiftJ_vec hφ hφ' hz.1 hz.2, mul_one]

include a in
theorem exists_mem_forms {ξ' : X.S → E2 →L[ℝ] F} (hξ' : ξ' ∈ B'.forms ℓ m) : ∃ ξ ∈ B.forms ℓ m, (fun y => ξ y ∘L shiftJ X.j κ y) = ξ' := by
  have hg : ∀ y v, shiftInv X.j κ y (shiftJ X.j κ y v) = v := fun y v => DFunLike.congr_fun (shiftInv_comp_shiftJ (a.inj y)) v
  have hg' : ∀ y v, shiftJ X.j κ y (shiftInv X.j κ y v) = v := fun y v => DFunLike.congr_fun (shiftJ_comp_shiftInv (a.inj y)) v
  refine ⟨fun y => ξ' y ∘L shiftInv X.j κ y, ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩,
    funext fun y => ContinuousLinearMap.ext fun v => congrArg (ξ' y) (hg y v)⟩
  · have h1 : shiftInv X.j κ y (X.j.J y v) = κ.J y (shiftInv X.j κ y v) := a.inj y (by rw [hg', shiftJ_comp, hg'])
    change ξ' y (shiftInv X.j κ y (X.j.J y v)) = -B.K y (ξ' y (shiftInv X.j κ y v))
    rw [h1, ← a.K y hy]; exact hξ'.1.anti y hy _
  · rw [hξ'.1.zero y hy, ContinuousLinearMap.zero_comp]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨φ', hφ', h2, h3⟩ := exists_restr_holChart (X := X) (κ₁ := X.j) (κ₂ := κ) hφ ((a.near hx).mono fun _ h => h.symm)
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (a.near hx)
    refine (forms_end hξ' hx hφ').congr (s₁ := s) fun p hp => ?_
    have h4 : X.polar φ' p = X.polar φ p := congrFun h2 _
    change ξ' (X.polar φ' p) (X.ds φ' (X.polar φ' p)) = ξ' (X.polar φ p) (shiftInv X.j κ _ (X.ds φ (X.polar φ p)))
    rw [h4, ds_congr h2 h3]
    have h6 := hg (X.polar φ p) (X.ds φ (X.polar φ p))
    rw [shiftJ_eq_id (hs p hp).2] at h6
    rw [h6]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart y
    have hn : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source := Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (φ'.open_source.mem_nhds hφ'.1)
    have h0 : ∀ z, z ∈ φ.source ∧ z ∈ φ'.source → chiFactor κ φ φ' z ≠ 0 := fun z hz => chiFactor_ne_zero hφ hφ' hz.1 hz.2 (a.inj z)
    refine ⟨φ, hφ, NodedSurface.hloc_congr (X := X) (forms_hloc hξ' hy hφ' hφ'.1 (c := fun z => (chiFactor κ φ φ' z)⁻¹) (hn.mono fun z hz =>
      (contDiffAt_inv ℝ (h0 z hz)).contMDiffAt.comp z (chiFactor_smooth hφ hφ' hz.1 hz.2))) ?_⟩
    filter_upwards [hn] with z hz
    change ξ' z (X.vec φ' z (chiFactor κ φ φ' z)⁻¹) = ξ' z (shiftInv X.j κ z (X.vec φ z 1))
    congr 1
    refine a.inj z ?_
    rw [hg', shiftJ_vec hφ hφ' hz.1 hz.2, mul_inv_cancel₀ (h0 z hz)]

include a in
theorem exists_formI (m : ℕ) : ∃ T : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m, ∀ x (y : X.S) v, B'.ev hℓ m y (T x) v = B.ev hℓ m y x (shiftJ X.j κ y v) := by
  obtain ⟨T, hT⟩ := CylEnd.exists_equiv (E := (B.sp ℓ hℓ) m) (E' := (B'.sp ℓ hℓ) m) (V := E2 →L[ℝ] F) (Y := X.S) (fun y => ContinuousLinearMap.precomp F (shiftJ X.j κ y) ∘L B.ev hℓ m y) (fun y => B'.ev hℓ m y)
    (fun x x' h => B.ev_inj fun y => ContinuousLinearMap.ext fun v => by
      have h1 := DFunLike.congr_fun (h y) (shiftInv X.j κ y v)
      have h2 : shiftJ X.j κ y (shiftInv X.j κ y v) = v := DFunLike.congr_fun (shiftJ_comp_shiftInv (a.inj y)) v
      change B.ev hℓ m y x (shiftJ X.j κ y (shiftInv X.j κ y v)) = B.ev hℓ m y x' (shiftJ X.j κ y (shiftInv X.j κ y v)) at h1
      rwa [h2] at h1)
    (fun _ _ h => B'.ev_inj h)
    (fun x => B'.exists_form (hℓ := hℓ) (a.mem_forms (B.ev_mem_forms x)))
    fun x => by
      obtain ⟨ξ, h1, h2⟩ := a.exists_mem_forms (B'.ev_mem_forms x)
      obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) h1
      exact ⟨v, fun y => (congrArg (fun L : E2 →L[ℝ] F => L ∘L shiftJ X.j κ y) (hv y)).trans (congrFun h2 y)⟩
  exact ⟨T, fun x y v => congrArg (fun L : E2 →L[ℝ] F => L v) (hT x y)⟩

/-- **`ξ ↦ ξ ∘ χ`** on the forms. -/
def formI (m : ℕ) : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m := (a.exists_formI hℓ m).choose

lemma formI_apply (x : (B.sp ℓ hℓ) m) (y : X.S) (v : E2) : B'.ev hℓ m y (a.formI hℓ m x) v = B.ev hℓ m y x (shiftJ X.j κ y v) := (a.exists_formI hℓ m).choose_spec x y v

lemma formI_near (x : (B.sp ℓ hℓ) m) {y : X.S} (hy : y ∈ N) : B'.ev hℓ m y (a.formI hℓ m x) = B.ev hℓ m y x :=
  ContinuousLinearMap.ext fun v => by rw [formI_apply, shiftJ_eq_id (a.eq y hy)]

lemma secI_symm_apply (v : (sec hB' ℓ hℓ) m) (y : X.S) : sev hB hℓ m y ((a.secI hB hB' hℓ m).symm v) = sev hB' hℓ m y v := by
  rw [← a.secI_apply hB hB' hℓ, ContinuousLinearEquiv.apply_symm_apply]

lemma formI_symm_near (x : (B'.sp ℓ hℓ) m) {y : X.S} (hy : y ∈ N) : B.ev hℓ m y ((a.formI hℓ m).symm x) = B'.ev hℓ m y x := by
  rw [← a.formI_near hℓ _ hy, ContinuousLinearEquiv.apply_symm_apply]

/-! ## 2. Frames and cut-off functions at one puncture -/

section One

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hW : Φ.x ∈ W.pts)

include a hW in
lemma isHolChart : (X.withJ κ).IsHolChart (Φ.φ.restrOpen N a.isOpen) Φ.x := by
  refine ⟨⟨Φ.hφ.1, a.sub hW⟩, Φ.hφ.2.1, fun (y : X.S) hy => ⟨(Φ.hφ.2.2 y hy.1).1, fun v => ?_⟩⟩
  change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) Φ.φ y (κ.J y v)) = _
  rw [a.eq y hy.2]; exact (Φ.hφ.2.2 y hy.1).2 v

/-- **The frame, restricted to `N`.** -/
def frame : B'.Frame V A' where
  φ := Φ.φ.restrOpen N a.isOpen
  x := Φ.x
  hφ := a.isHolChart Φ hW
  U := Φ.U ∩ N
  isOpen := Φ.isOpen.inter a.isOpen
  sub y hy := ⟨Φ.sub hy.1, hy.2⟩
  pt y hy h := Φ.pt y hy.1 h
  off := Or.inl hW
  J₀ := Φ.J₀
  S := Φ.S
  symm := Φ.symm
  smooth_S := Φ.smooth_S
  gap := Φ.gap
  Λ := Φ.Λ
  Λ' := Φ.Λ'
  smooth y hy h := Φ.smooth y hy.1 h
  smooth' y hy h := Φ.smooth' y hy.1 h
  bdd := Φ.bdd
  bdd' := Φ.bdd'
  inv y hy h := Φ.inv y hy.1 h
  proj y hy h v := by rw [a.P y h]; exact Φ.proj y hy.1 h v
  cplx y hy h v := by rw [a.K y h]; exact Φ.cplx y hy.1 h v
  rest _ k m := by
    obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) Φ.x).and (nhdsWithin_le_nhds (a.isOpen.mem_nhds (a.sub hW))))
    refine (Φ.rest hW k m).congr (s₁ := s) fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := hs p hp
    refine congrArg (· - Φ.S (p.2 : AddCircle (1 : ℝ))) (ContinuousLinearMap.ext fun v => ?_)
    set y := X.polar Φ.φ p with hy
    have e1 : (X.withJ κ).ds (Φ.φ.restrOpen N a.isOpen) y = X.ds Φ.φ y := ds_congr (X := X) rfl rfl y
    change Φ.Λ' y (B.P y (X.d Φ.Λ y (X.ds Φ.φ y) v) + B.K y (X.d Φ.Λ y (X.j.J y (X.ds Φ.φ y)) v) + (2 : ℝ) • A y (Φ.Λ y v) (X.ds Φ.φ y)) =
      Φ.Λ' y (B'.P y (X.d Φ.Λ y ((X.withJ κ).ds (Φ.φ.restrOpen N a.isOpen) y) v) + B'.K y (X.d Φ.Λ y (κ.J y ((X.withJ κ).ds (Φ.φ.restrOpen N a.isOpen) y)) v) + (2 : ℝ) • A' y (Φ.Λ y v) ((X.withJ κ).ds (Φ.φ.restrOpen N a.isOpen) y))
    rw [e1, a.P y h1, a.K y h1, a.A y h1, a.eq y h2, shiftJ_eq_id (a.eq y h2)]

/-- A cut-off function with support in `N`. -/
def cut {U : Set X.S} (χ : W.Cut U) (h : tsupport χ.χ ⊆ N) : (W.withJ κ).Cut (U ∩ N) := ⟨χ.χ, χ.smooth, subset_inter χ.supp h, χ.near⟩

/-- The cut-off functions at one end. -/
def endCut (C : Φ.EndCut) (h : tsupport C.χ.χ ⊆ N) : (a.frame Φ hW).EndCut where
  χ := cut C.χ h
  c := C.c
  smooth_c := C.smooth_c
  near_c := C.near_c
  sq := C.sq
  off := C.off
  at_x := C.at_x
  ge p hp := C.ge p ⟨hp.1.1, hp.2⟩

variable {Φ hW} {C : Φ.EndCut} {h : tsupport C.χ.χ ⊆ N}

/-- A function with support in `N`, read in the two charts. -/
lemma rd_eq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : OpenPartialHomeomorph X.S ℂ} (hN : IsOpen N) (g : X.S → G) (hg : ∀ y ∉ N, g y = 0) (p : ℝ × ℝ) : Frame.rd (X := X.withJ κ) (φ.restrOpen N hN) g p = Frame.rd (X := X) φ g p := by
  unfold Frame.rd
  by_cases h1 : expPolar p ∈ φ.target
  · by_cases h2 : X.polar φ p ∈ N
    · rw [if_pos h1, if_pos (show expPolar p ∈ (φ.restrOpen N hN).target from ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg fun h3 : expPolar p ∈ (φ.restrOpen N hN).target => h2 h3.2, hg _ h2]
  · rw [if_neg h1, if_neg fun h3 : expPolar p ∈ (φ.restrOpen N hN).target => h1 h3.1]

lemma cc_eq (p : ℝ × ℝ) : (a.endCut Φ hW C h).cc p = C.cc p := by
  by_cases hp : p ∈ EndBundle.cyl X Φ.φ Φ.U
  · by_cases h2 : X.polar Φ.φ p ∈ N
    · rw [C.cc_mem hp, (a.endCut Φ hW C h).cc_mem (show p ∈ EndBundle.cyl (X.withJ κ) (a.frame Φ hW).φ (a.frame Φ hW).U from ⟨⟨hp.1, h2⟩, hp.2, h2⟩)]; rfl
    · rw [C.cc_mem hp, (a.endCut Φ hW C h).cc_notMem fun h3 => h2 h3.1.2, C.off _ fun h3 => h2 (h h3)]
  · rw [C.cc_notMem fun h3 => hp ⟨h3.1, C.χ.supp h3.2⟩, (a.endCut Φ hW C h).cc_notMem fun h3 => hp ⟨h3.1.1, C.χ.supp h3.2⟩]

include a in
lemma antiForm_eq (φ : OpenPartialHomeomorph X.S ℂ) {y : X.S} (hy : y ∉ W.pts) (v : F) : B'.antiForm (φ.restrOpen N a.isOpen) y v = B.antiForm φ y v :=
  ContinuousLinearMap.ext fun w => by
    change (EndBundle.lam φ y w).re • B'.P y v - (EndBundle.lam φ y w).im • B'.K y v = _
    rw [a.P y hy, a.K y hy]; rfl

lemma pushF_eq {k : ℕ} (hk : 2 ≤ k) (u : Mdl.Sp V k (W.w_pos m Φ.x).le) (y : X.S) : (a.frame Φ hW).pushF C.χ.χ hk u y = Φ.pushF C.χ.χ hk u y := by
  by_cases hy : y ∈ W.pts
  · unfold Frame.pushF; rw [if_pos hy]; exact if_pos hy
  · unfold Frame.pushF; rw [if_neg hy]; exact (if_neg hy).trans (a.antiForm_eq _ hy _)

include h in
lemma eF_eq (M : Φ.EndMaps C hB hℓ m) (u : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le) (y : X.S) : B'.ev hℓ m y (a.formI hℓ m (M.eF u)) = (1 / 2 : ℝ) • (a.frame Φ hW).pushF C.χ.χ (show 2 ≤ ℓ + m by omega) u y := by
  refine Eq.trans ?_ (congrArg ((1 / 2 : ℝ) • ·) (a.pushF_eq (hW := hW) (C := C) (show 2 ≤ ℓ + m by omega) u y)).symm
  by_cases hy : y ∈ N
  · rw [formI_near a hℓ _ hy]; exact M.eF_apply u y
  · have e0 := M.eF_apply u y
    have e1 := Φ.pushF_off C.χ (show 2 ≤ ℓ + m by omega) u fun h' => hy (h h')
    rw [e1, smul_zero] at e0
    refine ContinuousLinearMap.ext fun w => ?_
    beta_reduce
    rw [formI_apply, e0, e1, smul_zero]; rfl

/-- **The maps at one end**: those for `j`, composed with the isomorphisms of the sections and of the forms. -/
def endMaps (M : Φ.EndMaps C hB hℓ m) : (a.frame Φ hW).EndMaps (a.endCut Φ hW C h) hB' hℓ m where
  cS := (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m : _ →L[ℝ] _) ∘L M.cS ∘L ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm : _ →L[ℝ] _)
  rS := M.rS ∘L ((a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm : _ →L[ℝ] _)
  eS := (a.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m : _ →L[ℝ] _) ∘L M.eS
  kS := M.kS
  cF := (a.formI hℓ m : _ →L[ℝ] _) ∘L M.cF ∘L ((a.formI hℓ m).symm : _ →L[ℝ] _)
  rF := M.rF ∘L ((a.formI hℓ m).symm : _ →L[ℝ] _)
  eF := (a.formI hℓ m : _ →L[ℝ] _) ∘L M.eF
  kF := M.kF
  cS_apply v (y : X.S) := by
    change sev hB' _ m y (a.secI hB hB' _ m (M.cS ((a.secI hB hB' _ m).symm v))) = _
    rw [secI_apply, M.cS_apply, secI_symm_apply]; rfl
  rS_apply v p := by
    change Mdl.val _ (M.rS ((a.secI hB hB' _ m).symm v)) p = _
    rw [M.rS_apply]
    simp only [secI_symm_apply]
    exact (Shifted.rd_eq a.isOpen _ (fun y hy => by rw [C.chi_zero fun h' => hy (h h'), zero_smul]) p).symm
  eS_apply u (y : X.S) := by
    change sev hB' _ m y (a.secI hB hB' _ m (M.eS u)) = _
    rw [secI_apply]; exact M.eS_apply u y
  kS_apply u p := (M.kS_apply u p).trans (by rw [a.cc_eq]; rfl)
  cF_apply ξ (y : X.S) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change B'.ev hℓ m y (a.formI hℓ m (M.cF ((a.formI hℓ m).symm ξ))) w = C.c y • B'.ev hℓ m y ξ w
    rw [formI_apply, M.cF_apply, _root_.smul_apply, ← a.formI_apply, ContinuousLinearEquiv.apply_symm_apply]
  rF_apply ξ p := by
    change Mdl.val _ (M.rF ((a.formI hℓ m).symm ξ)) p = _
    rw [M.rF_apply]
    refine Eq.trans (congrArg (fun g => Frame.rd Φ.φ g p) (funext fun (y : X.S) => ?_)) (Shifted.rd_eq a.isOpen (fun y : X.S => (2 * C.χ.χ y) • Φ.Λ' y (B'.ev hℓ m y ξ (X.ds Φ.φ y))) (fun y hy => by rw [C.chi_zero fun h' => hy (h h'), mul_zero, zero_smul]) p).symm
    by_cases hy : y ∈ N
    · rw [formI_symm_near a hℓ ξ hy]
    · rw [C.chi_zero fun h' => hy (h h'), mul_zero, zero_smul, zero_smul]
  eF_apply u y := by exact a.eF_eq (hW := hW) (h := h) hB hℓ M u y
  kF_apply u p := (M.kF_apply u p).trans (by rw [a.cc_eq]; rfl)

end One

/-! ## 3. All punctures -/

section All

variable (𝓕 : B.PunctureFrames A)

/-- **The frames at the punctures, restricted to `N`.** -/
abbrev frames : B'.PunctureFrames A' where
  V := fun x : W.Γ => 𝓕.V x
  i₁ := fun x : W.Γ => 𝓕.i₁ x
  i₂ := fun x : W.Γ => 𝓕.i₂ x
  i₃ := fun x : W.Γ => 𝓕.i₃ x
  Φ := fun x : W.Γ => a.frame (𝓕.Φ x) (Or.inl (𝓕.mem_Γ x))
  at_x := fun x : W.Γ => 𝓕.at_x x
  mem := fun x : W.Γ => ⟨𝓕.mem x, a.sub (Or.inl (𝓕.mem_Γ x))⟩

variable {𝓕 hB hℓ}

/-- **The cut-off functions**, with support in `N`. -/
def cuts (𝒞 : Cuts 𝓕 hB hℓ m) (h : ∀ x, tsupport (𝒞.χ x).χ ⊆ N ∧ tsupport (𝒞.C x).χ.χ ⊆ N) : Cuts (a.frames 𝓕) hB' hℓ m where
  χ := fun x : W.Γ => cut (𝒞.χ x) (h x).1
  one := fun x : W.Γ => 𝒞.one x
  C := fun x : W.Γ => a.endCut (𝓕.Φ x) (Or.inl (𝓕.mem_Γ x)) (𝒞.C x) (h x).2
  M := fun x : W.Γ => a.endMaps hB hB' hℓ (𝒞.M x)
  pos x y := 𝒞.pos x y
  disj x y hxy := 𝒞.disj x y hxy

include a in
/-- There are cut-off functions with support in `N`. -/
theorem exists_cuts : ∃ 𝒞 : Cuts 𝓕 hB hℓ m, ∀ x, tsupport (𝒞.χ x).χ ⊆ N ∧ tsupport (𝒞.C x).χ.χ ⊆ N :=
  SFT.Orientation.exists_cuts (hB := hB) (hℓ := hℓ) (m := m) 𝓕 (N := fun _ => N) fun x => a.isOpen.mem_nhds (a.sub (Or.inl x.2))

variable [DecidableEq W.Γ] [Fintype W.Γ]

omit [FiniteDimensional ℝ F] in
lemma sum_val {Y ι : Type*} (A : Y → F →L[ℝ] E2 →L[ℝ] F) (s : Finset ι) (f : ι → Y → F →L[ℝ] E2 →L[ℝ] F) (y : Y) (v : F) (w : E2) : (A + ∑ x ∈ s, f x) y v w = A y v w + ∑ x ∈ s, f x y v w := by
  simp only [Pi.add_apply, Finset.sum_apply, _root_.add_apply, _root_.sum_apply]

/-- Equality of punctures is decidable. -/
@[reducible] def dec (κ : AlmostComplexStructure E2 X.S) : DecidableEq (W.withJ κ).Γ := inferInstanceAs (DecidableEq W.Γ)

/-- There are finitely many punctures. -/
@[reducible] def fin (κ : AlmostComplexStructure E2 X.S) : Fintype (W.withJ κ).Γ := inferInstanceAs (Fintype W.Γ)

attribute [local instance] dec fin

/-- **The terms with the loops `S_x`, `x ∈ s`, correspond to each other.** -/
theorem term (𝒞 : Cuts 𝓕 hB hℓ m) (h : ∀ x, tsupport (𝒞.χ x).χ ⊆ N ∧ tsupport (𝒞.C x).χ.χ ⊆ N) (s : Finset W.Γ) : Shifted κ N B B' (𝒞.term s) (Cuts.term (W := W.withJ κ) (a.cuts hB' 𝒞 h) s) := by
  refine ⟨a.isOpen, a.sub, a.eq, a.inj, a.P, a.K, fun y hy v w => ?_⟩
  have h2 : ∀ x : W.Γ, (a.frame (𝓕.Φ x) (Or.inl (𝓕.mem_Γ x))).exTerm (𝒞.χ x).χ (Mdl.zeroLoop (𝓕.V x)) y v w = (𝓕.Φ x).exTerm (𝒞.χ x).χ (Mdl.zeroLoop (𝓕.V x)) y v (shiftJ X.j κ y w) := fun x => by
    by_cases hs : y ∈ N
    · rw [shiftJ_eq_id (a.eq y hs)]
      change (𝒞.χ x).χ y • B'.antiForm ((𝓕.Φ x).φ.restrOpen N a.isOpen) y ((𝓕.Φ x).exCoef (Mdl.zeroLoop (𝓕.V x)) y v) w = _
      rw [a.antiForm_eq _ hy]; rfl
    · have h3 : y ∉ tsupport (𝒞.χ x).χ := fun h' => hs ((h x).1 h')
      have h4 := (a.frame (𝓕.Φ x) (Or.inl (𝓕.mem_Γ x))).exTerm_off (χ := cut (𝒞.χ x) (h x).1) (Mdl.zeroLoop (𝓕.V x)) h3
      have h5 := (𝓕.Φ x).exTerm_off (χ := 𝒞.χ x) (Mdl.zeroLoop (𝓕.V x)) h3
      exact (congrArg (fun L : F →L[ℝ] E2 →L[ℝ] F => L v w) h4).trans (congrArg (fun L : F →L[ℝ] E2 →L[ℝ] F => L v (shiftJ X.j κ y w)) h5).symm
  exact (sum_val A' sᶜ (fun x : W.Γ => (a.frame (𝓕.Φ x) (Or.inl (𝓕.mem_Γ x))).exTerm (𝒞.χ x).χ (Mdl.zeroLoop (𝓕.V x))) y v w).trans
    ((congrArg₂ (· + ·) (a.A y hy v w) (Finset.sum_congr rfl fun x _ => h2 x)).trans (sum_val A sᶜ (fun x : W.Γ => (𝓕.Φ x).exTerm (𝒞.χ x).χ (Mdl.zeroLoop (𝓕.V x))) y v _).symm)

end All

end Shifted

end SFT.Orientation
