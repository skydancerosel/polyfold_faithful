import SFT.Orientation.LocalFrames
import SFT.Orientation.FreeEnds

/-!
# The free ends of a glued surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (coherent orientations and the gluing at the punctures between two levels); Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`X` is a surface, for example the disjoint union of two floors, and `X'` the surface which one obtains by gluing at some of the punctures, the interface. The other punctures are the free ends. `K` are parameters, for example the constants at the interface. The total gluing maps are `A : K × sec(X) ≅ sec(X') × G₀` and `Γ : forms(X) ≅ forms(X') × H₀`.

* **`IsLocalOn`**: on an open set `O ⊂ X` the first component of a gluing map is the composition with `j⁻¹`, `j : O → X'`, and it takes an element with support in `O` to `(v ∘ j⁻¹, 0)`. For a total gluing map `O` is the complement of the middle parts of the necks.
* `IsLocalOn.mono`: a smaller set `O`.
* `LocalS`, `LocalF`: the gluing maps of the sections and of the forms are local near the free ends; `localS_id`, `localF_id`: the identity.
* **`LocalS.freeSq`**, **`LocalF.freeSq`**: near a free end the exchange of the loops commutes with such a map.
* `FreeEnds`: the free ends of `X'` as punctures of `X`; `FreeEnds.frames`, `FreeEnds.cuts`: the frames and the cut-off functions of `X` at the free ends, composed with `τ = j⁻¹`.
* **`FreeEnds.isFreeGlue`**: the exchanges at the free ends of `X` and of `X'` satisfy `IsFreeGlue`.
* **`IsSurfOr.free`**: if the total gluing takes the orientation for the loops at the interface to the complex orientation, then it takes the orientation of `D` for the free ends `l` and the ends `l₀` at the interface, with `l₀` glued first, to the orientation of the glued operator for `l`.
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

/-! ## 1. Gluing maps which are local on an open set -/

section Local

variable {S S' : Type*} {E G G₀ M M' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G] [AddCommGroup G₀] [Module ℝ G₀] [AddCommGroup M] [Module ℝ M] [AddCommGroup M'] [Module ℝ M']

/-- **The map `A : E → G × G₀` is the composition with `j⁻¹` on the set `O`.** `ev y v` is the value of `v ∈ E` at `y ∈ S`; it may contain the parameters, for example `h(y) + ∑ b_z β_z(y)`. `ev' y' g` is the value of `g ∈ G` at `y' ∈ S'`, and `evj y g` the one at `j(y)`, read at `y`. `N`, `N'` are the points
with weights, where there is no condition. -/
structure IsLocalOn (N : Set S) (N' : Set S') (O : Set S) (j : S → S') (ev : S → E →ₗ[ℝ] M) (evj : S → G →ₗ[ℝ] M) (ev' : S' → G →ₗ[ℝ] M') (A : E →ₗ[ℝ] G × G₀) : Prop where
  val : ∀ y ∈ O, y ∉ N → ∀ v, evj y (A v).1 = ev y v
  anti : ∀ v, (∀ y ∉ O, y ∉ N → ev y v = 0) → (A v).2 = 0
  off : ∀ v, (∀ y ∉ O, y ∉ N → ev y v = 0) → ∀ y' ∉ j '' O, y' ∉ N' → ev' y' (A v).1 = 0

variable {N : Set S} {N' : Set S'} {O O₁ : Set S} {j : S → S'} {ev : S → E →ₗ[ℝ] M} {evj : S → G →ₗ[ℝ] M} {ev' : S' → G →ₗ[ℝ] M'} {A : E →ₗ[ℝ] G × G₀}

/-- **A smaller set.** -/
theorem IsLocalOn.mono (h : IsLocalOn N N' O j ev evj ev' A) (hO : O₁ ⊆ O) {j₁ : S → S'} {evj₁ : S → G →ₗ[ℝ] M} (hj : ∀ y ∈ O₁, j₁ y = j y) (hev : ∀ y ∈ O₁, evj₁ y = evj y) (h0 : ∀ y ∈ O, y ∉ N → ∀ g, evj y g = 0 → ev' (j y) g = 0) (hN : ∀ y ∈ O, y ∈ N → j y ∈ N') :
    IsLocalOn N N' O₁ j₁ ev evj₁ ev' A where
  val y hy hyN v := by rw [hev y hy]; exact h.val y (hO hy) hyN v
  anti v hv := h.anti v fun y hy => hv y fun h1 => hy (hO h1)
  off v hv y' hy' hN' := by
    by_cases h1 : y' ∈ j '' O
    · obtain ⟨y, hy, rfl⟩ := h1
      have hyN : y ∉ N := fun h2 => hN' (hN y hy h2)
      exact h0 y hy hyN _ ((h.val y hy hyN v).trans (hv y (fun h2 => hy' ⟨y, h2, hj y h2⟩) hyN))
    · exact h.off v (fun y hy => hv y fun h2 => hy (hO h2)) y' h1 hN'

/-- The identity is an example, on every set. -/
theorem isLocalOn_id (N O : Set S) (ev : S → E →ₗ[ℝ] M) : IsLocalOn N N O id ev ev ev (LinearMap.inl ℝ E G₀) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ hv y' hy' hN => hv y' (fun h => hy' ⟨y', h, rfl⟩) hN⟩

end Local

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} (a : SurfLoc B B' A A') {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}
  {K G₀ H₀ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-! ## 2. The gluing maps near a free end -/

section Pull

variable {S : (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀} {Γ : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × H₀}

variable (hℓ S) in
/-- **The gluing map `S` of the sections is local near the free ends**: where `τ⁻¹` is defined, it is the composition with `τ`. `ev y (b, h)` is the value of the section `h` with the parameters `b`, for example `h(y) + ∑ b_z β_z(y)`; the parameters do not change the values where `τ⁻¹` is defined, that is, the cut-off functions
`β_z` are supported on the necks. -/
structure LocalS (ev : X.S → (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F) : Prop where
  loc : IsLocalOn W.pts W'.pts a.τ.target a.τ.symm ev (fun y => valS m hB' hℓ (a.τ.symm y)) (valS m hB' hℓ) S.toLinearEquiv.toLinearMap
  near : ∀ y ∈ a.τ.target, y ∉ W.pts → ∀ v, ev y v = valS m hB hℓ y v.2
  zero : ∀ y ∉ W.pts, ∀ h, ev y (0, h) = valS m hB hℓ y h

/-- The value of a form on `X'` at `τ⁻¹(y)`, read at `y`. -/
def evjF (y : X.S) : ((B'.sp ℓ hℓ) m) →ₗ[ℝ] (E2 →L[ℝ] F) := (ContinuousLinearMap.precomp F (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm y : E2 →L[ℝ] E2)).toLinearMap ∘ₗ valF B' m hℓ (a.τ.symm y)

variable (hℓ Γ) in
/-- **The gluing map `Γ` of the forms is local near the free ends.** -/
abbrev LocalF : Prop := IsLocalOn W.pts W'.pts a.τ.target a.τ.symm (valF B m hℓ) (evjF a) (valF B' m hℓ) Γ.toLinearEquiv.toLinearMap

lemma evjF_D {y : X'.S} (hy : y ∈ a.τ.source) (ξ : (B'.sp ℓ hℓ) m) (w : E2) : evjF a (a.τ y) ξ (a.D y w) = B'.ev hℓ m y ξ w := by
  change B'.ev hℓ m (a.τ.symm (a.τ y)) ξ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (a.τ y) (a.D y w)) = _
  rw [a.symm_D hy, a.τ.left_inv hy]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Φ : B.Frame V A} {x' : X'.S} {evK : X.S → (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F} (hx : x' ∈ a.τ.source) (hτ : a.τ x' = Φ.x) (hW : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U)

variable (hℓ) in
/-- `(h, v) ↦ S (v, h)`. -/
def swapS (S : (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀) : (((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) →ₗ[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀ :=
  S.toLinearEquiv.toLinearMap ∘ₗ (LinearEquiv.prodComm ℝ _ _).toLinearMap

variable (hℓ) in
/-- `(ξ, 0) ↦ Γ ξ`. -/
def oneF (Γ : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × H₀) : (((B.sp ℓ hℓ) m) × PUnit.{1}) →ₗ[ℝ] ((B'.sp ℓ hℓ) m) × H₀ := Γ.toLinearEquiv.toLinearMap ∘ₗ LinearMap.fst ℝ _ _

lemma not_image {N : Set X.S} (hN : IsOpen N) {y : X'.S} (hy : y ∉ (a.shr hN).τ.source) : y ∉ a.τ.symm '' (a.shr hN).τ.target := fun ⟨_, hz, e⟩ => hy (e ▸ (a.shr hN).τ.map_target hz)

lemma symm_pts {y : X.S} (hy : y ∈ a.τ.target) (hN : y ∈ W.pts) : a.τ.symm y ∈ W'.pts := (a.pts _ (a.τ.map_target hy)).2 (by rwa [a.τ.right_inv hy])

/-- **Near a free end the gluing map of the sections is the composition with `τ`.** -/
theorem LocalS.isPull (h : LocalS a hℓ S evK) : IsPull (a.shift Φ hx hτ hW hU) (valS m hB hℓ) (valS m hB hℓ) (valS m hB' hℓ) (valS m hB' hℓ) (swapS hℓ S) := by
  have h1 := IsLocalOn.mono (O₁ := (a.shr Φ.isOpen).τ.target) h.loc (fun _ hy => hy.2) (j₁ := a.τ.symm) (evj₁ := fun y => valS m hB' hℓ (a.τ.symm y)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => h) fun y hy hN => symm_pts a hy hN
  refine ⟨fun y hy hyW v => ?_, fun g hg => h1.anti (0, g) fun y hy hN => (h.zero y hN g).trans (hg y hy), fun g hg y hy hyW => h1.off (0, g) (fun y hy hN => (h.zero y hN g).trans (hg y hy)) y (not_image a Φ.isOpen hy) hyW⟩
  have e := h1.val _ ((a.shr Φ.isOpen).τ.map_source hy) (a.notMem hy.1 hyW) (v.2, v.1)
  have e1 : a.τ.symm ((a.shr Φ.isOpen).τ y) = y := a.τ.left_inv hy.1
  rw [e1] at e
  exact congrArg (Φ.Λ' (a.τ y)) (e.trans (h.near _ (a.τ.map_source hy.1) (a.notMem hy.1 hyW) (v.2, v.1)))

/-- **Near a free end the gluing map of the forms is the composition with `τ`.** -/
theorem LocalF.isPull (h : LocalF a hℓ Γ) : IsPull (a.shift Φ hx hτ hW hU) (valF B m hℓ) (dsF m hℓ Φ) (valF B' m hℓ) (dsF m hℓ (a.frame Φ hx hτ hW hU)) (oneF hℓ Γ) := by
  have h1 := IsLocalOn.mono (O₁ := (a.shr Φ.isOpen).τ.target) h (fun _ hy => hy.2) (j₁ := a.τ.symm) (evj₁ := evjF a) (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy _ ξ h2 => ContinuousLinearMap.ext fun w => by
    have h3 := evjF_D a (a.τ.map_target hy) ξ w
    rw [a.τ.right_inv hy, h2] at h3
    exact h3.symm) fun y hy hN => symm_pts a hy hN
  refine ⟨fun y hy hyW v => ?_, fun g hg => h1.anti g fun y hy _ => hg y hy, fun g hg y hy hyW => h1.off g (fun y hy _ => hg y hy) y (not_image a Φ.isOpen hy) hyW⟩
  have e := congrArg (fun T : E2 →L[ℝ] F => T (a.D y (X'.ds (a.τ.trans Φ.φ) y))) (h1.val _ ((a.shr Φ.isOpen).τ.map_source hy) (a.notMem hy.1 hyW) v.1)
  have e2 : B'.ev hℓ m y (Γ v.1).1 (X'.ds (a.τ.trans Φ.φ) y) = B.ev hℓ m (a.τ y) v.1 (X.ds Φ.φ (a.τ y)) := (evjF_D a hy.1 _ _).symm.trans (e.trans (congrArg (B.ev hℓ m (a.τ y) v.1) (a.ds_eq Φ.hφ hx hτ hy.1 (Φ.sub hy.2))))
  exact congrArg (fun w => Φ.Λ' (a.τ y) ((2 : ℝ) • w)) e2

/-! ## 3. The exchange at a free end -/

variable [FiniteDimensional ℝ K] [CompleteSpace K] [CompleteSpace G₀] [CompleteSpace H₀] {C : Φ.EndCut} (hC : tsupport C.χ.χ ⊆ (a.shift Φ hx hτ hW hU).τ.target) (M : Φ.EndMaps C hB hℓ m)
  (M' : (a.frame Φ hx hτ hW hU).EndMaps ((a.shift Φ hx hτ hW hU).cut (a.frame_mem Φ hx hτ hW hU) hτ C hC) hB' hℓ m)

/-- **The exchange at a free end commutes with the gluing map of the sections.** -/
theorem LocalS.freeSq (h : LocalS a hℓ S evK) : FreeSq S (mapE (two_le' hℓ m) (.refl ℝ V) (a.w_eq Φ hx hτ hW m) (W.w_pos m Φ.x).le (W'.w_pos m x').le) M.spliceS M'.spliceS := fun v x p =>
  (LocalS.isPull a hx hτ hW hU h).square (reading_secs _) ext_secs hC ((a.shift Φ hx hτ hW hU).cut_supp _ hτ C hC) ((a.shift Φ hx hτ hW hU).cut_eq _ hτ C hC) (isExch_secs M) (isExch_secs M') (b := mapE (two_le' hℓ m) (.refl ℝ V) (a.w_eq Φ hx hτ hW m) (W.w_pos m Φ.x).le (W'.w_pos m x').le)
    (fun u q => val_mapE _ _ _ u q) x v p

/-- **The exchange at a free end commutes with the gluing map of the forms.** -/
theorem LocalF.freeSq (h : LocalF a hℓ Γ) : FreeSqF Γ (mapE (two_le hℓ m) (.refl ℝ V) (a.w_eq Φ hx hτ hW m) (W.w_pos m Φ.x).le (W'.w_pos m x').le) M.spliceF M'.spliceF := fun y q =>
  (LocalF.isPull a hx hτ hW hU h).square (reading_forms _) ext_forms hC ((a.shift Φ hx hτ hW hU).cut_supp _ hτ C hC) ((a.shift Φ hx hτ hW hU).cut_eq _ hτ C hC) (isExch_forms M) (isExch_forms M') (b := mapE (two_le hℓ m) (.refl ℝ V) (a.w_eq Φ hx hτ hW m) (W.w_pos m Φ.x).le (W'.w_pos m x').le)
    (fun u p => val_mapE _ _ _ u p) y PUnit.unit q

end Pull

/-- **The identity is an example**: no parameters, no interface, `τ = 1`. -/
theorem localS_id (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (hB : B.IsMatched) : LocalS (SurfLoc.refl B A) (m := m) (hB := hB) (hB' := hB) hℓ (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} _) fun y => valS m hB hℓ y ∘ₗ LinearMap.snd ℝ PUnit.{1} _ where
  loc := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ hv y' hy' hN => hv y' (fun _ => hy' ⟨y', mem_univ _, rfl⟩) hN⟩
  near _ _ _ _ := rfl
  zero _ _ _ := rfl

theorem localF_id (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) : LocalF (SurfLoc.refl B A) (m := m) hℓ ((punitE ((B.sp ℓ hℓ) m)).trans (ContinuousLinearEquiv.prodComm ℝ PUnit.{1} _)) where
  val y _ _ ξ := ContinuousLinearMap.ext fun w => by
    have h := evjF_D (SurfLoc.refl B A) (y := y) (mem_univ y) ξ w
    have h1 : (SurfLoc.refl B A).D y w = w := congrArg (fun T : E2 →L[ℝ] E2 => T w) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := y))
    rw [h1] at h; exact h
  anti _ _ := rfl
  off _ hv y' hy' hN := hv y' (fun _ => hy' ⟨y', mem_univ _, rfl⟩) hN

/-! ## 4. All free ends -/

section Ends

variable (𝓕 : B.PunctureFrames A)

/-- **The free ends**: the punctures of the glued surface, as punctures of `X`. They lie where `τ` is defined. -/
structure FreeEnds where
  f : W'.Γ ↪ W.Γ
  mem : ∀ i : W'.Γ, i.1 ∈ a.τ.source
  eq : ∀ i : W'.Γ, a.τ i.1 = (f i).1

/-- All punctures are free if nothing is glued. -/
def FreeEnds.refl (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) : FreeEnds (SurfLoc.refl B A) := ⟨.refl _, fun _ => mem_univ _, fun _ => rfl⟩

namespace FreeEnds

variable {a} (e : FreeEnds a)

lemma at_x (i : W'.Γ) : a.τ i.1 = (𝓕.Φ (e.f i)).x := (e.eq i).trans (𝓕.at_x _).symm

/-- **The frames at the free ends, composed with `τ`.** -/
abbrev frames : B'.PunctureFrames A' where
  V i := 𝓕.V (e.f i)
  Φ i := a.frame (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _)
  at_x _ := rfl
  mem i := a.frame_mem (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _)

variable {𝓕}

/-- **The cut-off functions at the free ends, composed with `τ`**, if their supports lie where `τ⁻¹` is defined. -/
def cuts (𝒞 : Cuts 𝓕 hB hℓ m) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ a.τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ a.τ.target) (hB' : B'.IsMatched) : Cuts (e.frames 𝓕) hB' hℓ m where
  χ i := a.cut (𝒞.χ (e.f i)) (h1 i)
  one i := (a.cut_eq _ (h1 i) (e.mem i)).trans ((congrArg (𝒞.χ (e.f i)).χ (e.at_x 𝓕 i)).trans (𝒞.one _))
  C i := (a.shift (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _)).cut (a.frame_mem _ (e.mem i) (e.at_x 𝓕 i) _ _) (e.at_x 𝓕 i) (𝒞.C (e.f i)) fun _ hy => ⟨(𝒞.C (e.f i)).χ.supp hy, h2 i hy⟩
  M i := (((e.frames 𝓕).Φ i).nonempty_endMaps _ hB' hℓ m ((e.frames 𝓕).mem_Γ i) ((e.frames 𝓕).mem i)).some
  pos i := Shift.cut_pos _ _ _ _ _ (𝒞.pos (e.f i))
  disj i j hij := by
    refine Disjoint.mono (Shift.cut_image _ _ _ _ _) (Shift.cut_image _ _ _ _ _) (Set.disjoint_left.2 ?_)
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e1⟩
    have e2 : z = y := a.τ.symm.injOn (h2 j hz) (h2 i hy) e1
    exact Set.disjoint_left.1 (𝒞.disj _ _ fun h => hij (e.f.injective h)) hy (e2 ▸ hz)

variable {S : (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀} {Γ : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × H₀}
  [FiniteDimensional ℝ K] [CompleteSpace K] [CompleteSpace G₀] [CompleteSpace H₀] {evK : X.S → (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F} {𝒞 : Cuts 𝓕 hB hℓ m} (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ a.τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ a.τ.target)

include h2 in
lemma supp_target (i : W'.Γ) : tsupport (𝒞.C (e.f i)).χ.χ ⊆ (a.shift (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _)).τ.target := fun _ hy => ⟨(𝒞.C (e.f i)).χ.supp hy, h2 i hy⟩

/-- The spaces of the operator of an end, for the two names of the weight. -/
def endE (𝓕 : B.PunctureFrames A) (m : ℕ) {k : ℕ} (hk : 2 ≤ k) (i : W'.Γ) : Mdl.Sp (𝓕.V (e.f i)) k (W.w_pos m (𝓕.Φ (e.f i)).x).le ≃L[ℝ] Mdl.Sp (𝓕.V (e.f i)) k (W'.w_pos m i.1).le :=
  mapE hk (.refl ℝ (𝓕.V (e.f i))) (a.w_eq (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) m) (W.w_pos m _).le (W'.w_pos m _).le

variable (𝓕) in
/-- **The operators of the free ends** are the same, up to the names of the weights. -/
theorem near_end (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (i : W'.Γ) : Near (e.endE 𝓕 m (two_le' hℓ m) i) (e.endE 𝓕 m (two_le hℓ m) i) (capF (capGap_frame (S := (𝓕.Φ (e.f i)).loop) m (𝓕.Φ (e.f i)).gap) (ℓ + m)) (capF (capGap_frame (S := ((e.frames 𝓕).Φ i).loop) m ((e.frames 𝓕).Φ i).gap) (ℓ + m)) :=
  near_mapE (two_le hℓ m) (a.w_eq (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) m) (fun _ => rfl) (fun _ _ => rfl) _ _

variable (𝓕) in
/-- The same for the loops `0`. -/
theorem near_zero (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (i : W'.Γ) : Near (e.endE 𝓕 m (two_le' hℓ m) i) (e.endE 𝓕 m (two_le hℓ m) i) (capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V (e.f i))) m (𝓕.adm_zero (e.f i))) (ℓ + m)) (capF (capGap_frame (S := Mdl.zeroLoop ((e.frames 𝓕).V i)) m ((e.frames 𝓕).adm_zero i)) (ℓ + m)) :=
  near_mapE (two_le hℓ m) (a.w_eq (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) m) (fun _ => rfl) (fun _ _ => rfl) _ _

/-- **The orientations of the free ends.** -/
def ends (hℓ : 2 ≤ ℓ) (u : EndOrs 𝓕 m ℓ) : EndOrs (e.frames 𝓕) m ℓ := fun i => glue (e.near_end 𝓕 m ℓ hℓ i) (u (e.f i))

variable [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U} {s₀ : Finset W.Γ} {b : K →L[ℝ] (B.sp ℓ hℓ) m} {S₀ : FredholmOp G₀ H₀}

/-- **The exchanges at the free ends of the two surfaces satisfy `IsFreeGlue`**, if the gluing maps are local near the free ends and take the operator with the loops at the interface to the operator with the loops `0` at the free ends, beside `S₀`. -/
theorem isFreeGlue (hS : LocalS a hℓ S evK) (hΓ : LocalF a hℓ Γ) (hs : ∀ i, e.f i ∉ s₀) (base : Near S Γ (colsOp b ((surfEx 𝒞 hA hE).T s₀)) (prodOp ((surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE').T ∅) S₀)) :
    EndExchange.IsFreeGlue (surfEx 𝒞 hA hE) (surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE') e.f s₀ b S₀ S Γ (e.endE 𝓕 m (two_le' hℓ m)) (e.endE 𝓕 m (two_le hℓ m)) where
  notMem := hs
  base := base
  U := e.near_end 𝓕 m ℓ hℓ
  Z := e.near_zero 𝓕 m ℓ hℓ
  sq i := hS.freeSq a (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _) (e.supp_target h2 i) (𝒞.M (e.f i)) ((e.cuts 𝒞 h1 h2 hB').M i)
  sq' i := hΓ.freeSq a (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) (𝓕.mem _) (e.supp_target h2 i) (𝒞.M (e.f i)) ((e.cuts 𝒞 h1 h2 hB').M i)

/-- **The gluing maps of the operators on the two surfaces.** -/
theorem near_crF (hS : LocalS a hℓ S evK) (hΓ : LocalF a hℓ Γ) (hs : ∀ i, e.f i ∉ s₀) (hs' : s₀ ∪ Finset.univ.map e.f = Finset.univ) (base : Near S Γ (colsOp b ((surfEx 𝒞 hA hE).T s₀)) (prodOp ((surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE').T ∅) S₀)) :
    Near S Γ (colsOp b (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') S₀) := by
  have k := (e.isFreeGlue h1 h2 hS hΓ hs base).near_free Finset.univ Finset.univ hs'
  rwa [surfEx_univ, surfEx_univ] at k

end FreeEnds

/-- Two names of the same operators. -/
lemma tr_totGlueOr {E₁ F₁ G₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [FiniteDimensional ℝ K] [CompleteSpace K] [CompleteSpace G₀] [CompleteSpace H₀] {A₁ : (K × E₁) ≃L[ℝ] (G₁ × G₀)} {Γ₁ : F₁ ≃L[ℝ] (H₁ × H₀)} {b : K →L[ℝ] F₁} {T T' : FredholmOp E₁ F₁} {R R' : FredholmOp G₁ H₁} {S₀ : FredholmOp G₀ H₀} (hT : T = T') (hR : R = R') (c : Cpt T T') (c' : Cpt R R')
    (n : Near A₁ Γ₁ (colsOp b T) (prodOp R S₀)) (n' : Near A₁ Γ₁ (colsOp b T') (prodOp R' S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) (r : Or T) : SFT.Orientation.tr c' (totGlueOr n h₀ (colsOr b κ r)) = totGlueOr n' h₀ (colsOr b κ (SFT.Orientation.tr c r)) := by
  subst hT hR
  rw [tr_self, tr_self]

variable {𝓕} {S : (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀} {Γ : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × H₀}
  [FiniteDimensional ℝ K] [CompleteSpace K] [CompleteSpace G₀] [CompleteSpace H₀] {evK : X.S → (K × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] F} {𝒞 : Cuts 𝓕 hB hℓ m}
  [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] {h : IsCxMatched B} {h' : IsCxMatched B'} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U}
  {s₀ : Finset W.Γ} {b : K →L[ℝ] (B.sp ℓ hℓ) m} {S₀ : FredholmOp G₀ H₀}

/-- **The free ends of a glued surface.** `D` on `X` goes to `D'` on `X'` by the total gluing `S`, `Γ` at the ends `s₀` of the interface, which is local near the free ends (`hS`, `hΓ`). Let `r₀` be the orientation for the loops at the interface, in the order `l₀`, and suppose that the total gluing takes `κ ∧ r₀`, with
the loops `0` at the free ends, to the complex orientation (`neck`). Then it takes `κ ∧ r` to the orientation of `D'` for the order `l` of the free ends, where `r` is the orientation of `D` for the order in which the ends `l₀` are glued first, then `l`. The orientations of the ends are the same. The cut-off
functions `𝒞'` on `X'` are arbitrary. -/
theorem IsSurfOr.free (e : FreeEnds a) (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ a.τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ a.τ.target) (hS : LocalS a hℓ S evK) (hΓ : LocalF a hℓ Γ) (hs : ∀ i, e.f i ∉ s₀) (hs' : s₀ ∪ Finset.univ.map e.f = Finset.univ)
    (base : Near S Γ (colsOp b ((surfEx 𝒞 hA hE).T s₀)) (prodOp ((surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE').T ∅) S₀)) (h₀ : IsIso S₀) (κ : Or (zK K)) {u : EndOrs 𝓕 m ℓ} {l₀ : List W.Γ} {r₀ : Or ((surfEx 𝒞 hA hE).T s₀)} (hr₀ : EndExchange.Glued (surfStart 𝒞 h hA hE u) l₀ s₀ r₀)
    (neck : totGlueOr base h₀ (colsOr b κ r₀) = (surfStart (e.cuts 𝒞 h1 h2 hB') h' hA' hE' (e.ends hℓ u)).c) {l : List W'.Γ} (hl : ∀ i, i ∈ l) {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u (l.map e.f ++ l₀) r)
    (n : Near S Γ (colsOp b (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') S₀)) (𝒞' : Cuts (e.frames 𝓕) hB' hℓ m) : IsSurfOr 𝒞' h' hA' hE' (e.ends hℓ u) l (totGlueOr n h₀ (colsOr b κ r)) := by
  refine IsSurfOr.cuts (𝒞 := e.cuts 𝒞 h1 h2 hB') ?_ 𝒞'
  have hf := e.isFreeGlue h1 h2 hS hΓ hs base
  have key := hr₀.free hf h₀ κ Finset.univ hs' hr (Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hl i))
  have e1 : hf.start h₀ κ (surfStart 𝒞 h hA hE u) r₀ = surfStart (e.cuts 𝒞 h1 h2 hB') h' hA' hE' (e.ends hℓ u) := by
    have e2 : ∀ i, glue (hf.Z i) ((surfStart 𝒞 h hA hE u).z (e.f i)) = (surfStart (e.cuts 𝒞 h1 h2 hB') h' hA' hE' (e.ends hℓ u)).z i := fun i => glue_mapE_zeroOr (two_le hℓ m) (a.w_eq (𝓕.Φ (e.f i)) (e.mem i) (e.at_x 𝓕 i) (Or.inl (𝓕.mem_Γ _)) m) (fun _ => rfl) _ _ _
    exact congrArg₂ (fun o z => (⟨o, _, z⟩ : (surfEx (e.cuts 𝒞 h1 h2 hB') hA' hE').Start)) neck (funext e2)
  rw [e1] at key
  unfold IsSurfOr
  rw [tr_totGlueOr (surfEx_univ 𝒞 hA hE).symm (surfEx_univ _ hA' hE').symm (cpt_univ 𝒞 hA hE) (cpt_univ _ hA' hE') n (hf.near_free Finset.univ Finset.univ hs') h₀ κ r]
  exact key

end Ends

end SFT.Orientation
