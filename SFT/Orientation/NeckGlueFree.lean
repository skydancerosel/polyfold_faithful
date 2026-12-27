import SFT.Orientation.NeckGlueNear
import SFT.Orientation.NeckCstFields
import SFT.Orientation.FreeBase
import SFT.Orientation.ConstAverage
import SFT.Orientation.ConstGlue

/-!
# The free ends of a surface with necks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). The punctures of `X` are the punctures of the pairs, where the necks are, and the free punctures, which are the punctures of `X'`.

* `NeckSurf.away`: the points of `X` away from the necks; `NeckSurf.Wide`: the neighbourhoods `s > R_i - 7` of the punctures of the pairs are disjoint and contain no other puncture.
* `NeckSurf.freeEnds`: the punctures of `X'` as punctures of `X`; `NeckSurf.neckΓ`: the punctures of the pairs; `NeckSurf.union_free`: these are all punctures.
* **`NeckSurf.exists_gluing`**: there are gluing maps of the sections and of the forms, local away from the necks, which compare the operator on `X` with the operator on `X'` and the operators `N_{S_i}` with the constants.
* **`NeckSurf.GlueS.isSurfOr`**: the orientation glued along the necks is the orientation of `X'`, if this holds for the operators with the loop `0` at the free ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

namespace NeckSurf

/-! ## 1. The free punctures -/

section Ends

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) [Fintype 𝒩]

/-- **The points away from the necks.** -/
def away (_N : NeckSurf a Φ J R) : Set X.S := (⋃ ci : Bool × 𝒩, closure (cap (Φ ci.1 ci.2) (R ci.2 - 7)))ᶜ

theorem isOpen_away : IsOpen N.away := (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl

variable {N} in
lemma mem_away {y : X.S} : y ∈ N.away ↔ ∀ c i, y ∉ closure (cap (Φ c i) (R i - 7)) := by simp [away]

theorem disjoint_away (c : Bool) (i : 𝒩) : Disjoint (cap (Φ c i) (R i - 6)) N.away :=
  disjoint_left.2 fun _ hy h => mem_away.1 h c i (subset_closure (cap_anti (by linarith) hy))

/-- **The necks are long**: the neighbourhoods `s > R_i - 7` of the punctures of the pairs are disjoint, and there is no other puncture in their closure. -/
structure Wide (_N : NeckSurf a Φ J R) : Prop where
  sep : ∀ b i b' i', (b, i) ≠ (b', i') → Disjoint (cap (Φ b i) (R i - 7)) (cap (Φ b' i') (R i' - 7))
  only : ∀ c i, ∀ y ∈ W.Γ, y ∈ closure (cap (Φ c i) (R i - 7)) → y = (Φ c i).x

variable {N} (w : N.Wide)

lemma x_mem_ccap (c : Bool) (i : 𝒩) (r : ℝ) : (Φ c i).x ∈ ccap (Φ c i) r := ⟨(Φ c i).hφ.1, by rw [(Φ c i).hφ.2.1, norm_zero]; exact (Real.exp_pos _).le⟩

include N in
lemma source_of_Γ {y : X'.S} (hy : y ∈ W'.Γ) : y ∈ a.τ.source := by
  by_contra h
  obtain ⟨i, hi⟩ := N.cover y h
  exact N.free i y hi (Or.inl hy)

include w in
/-- A puncture where `τ⁻¹` is defined lies away from the necks. -/
lemma Wide.away_of_Γ {y : X.S} (hy : y ∈ W.Γ) (h : y ∈ a.τ.target) : y ∈ N.away := mem_away.2 fun c i hc => by
  obtain rfl := w.only c i y hy hc
  exact (N.target _).2 ⟨c, i, x_mem_ccap c i _⟩ h

/-- **The punctures of `X'` are punctures of `X`** away from the necks. -/
def freeEnds : FreeEnds (a.shr N.isOpen_away) where
  f := ⟨fun i => ⟨a.τ i.1, (N.Γ_iff _ (source_of_Γ (N := N) i.2)).1 i.2⟩, fun i j e => Subtype.ext (a.τ.injOn (source_of_Γ (N := N) i.2) (source_of_Γ (N := N) j.2) (congrArg Subtype.val e))⟩
  mem i := by
    have h := source_of_Γ (N := N) i.2
    exact ⟨h, w.away_of_Γ ((N.Γ_iff _ h).1 i.2) (a.τ.map_source h)⟩
  eq _ := rfl

variable (N) in
/-- **The punctures of the pairs.** -/
def neckΓ [DecidableEq W.Γ] : Finset W.Γ := Finset.univ.image fun ci : Bool × 𝒩 => ⟨(Φ ci.1 ci.2).x, N.x_mem ci.1 ci.2⟩

theorem free_notMem [DecidableEq W.Γ] (i : W'.Γ) : (N.freeEnds w).f i ∉ N.neckΓ := fun h => by
  obtain ⟨⟨c, j⟩, -, e⟩ := Finset.mem_image.1 h
  have e' : (Φ c j).x = a.τ i.1 := congrArg Subtype.val e
  exact (N.target (a.τ i.1)).2 ⟨c, j, by rw [← e']; exact x_mem_ccap c j _⟩ (a.τ.map_source (source_of_Γ (N := N) i.2))

/-- **Every puncture of `X` belongs to a pair or is a puncture of `X'`.** -/
theorem union_free [DecidableEq W.Γ] [Fintype W.Γ] [Fintype W'.Γ] : N.neckΓ ∪ Finset.univ.map (N.freeEnds w).f = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => by
  by_cases h : x.1 ∈ a.τ.target
  · refine Finset.mem_union_right _ (Finset.mem_map.2 ⟨⟨a.τ.symm x.1, (N.Γ_iff _ (a.τ.map_target h)).2 ?_⟩, Finset.mem_univ _, Subtype.ext (a.τ.right_inv h)⟩)
    rw [a.τ.right_inv h]; exact x.2
  · obtain ⟨c, i, hc⟩ := (N.target _).1 h
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(c, i), Finset.mem_univ _, Subtype.ext (w.only c i _ x.2 (subset_closure (ccap_sub_cap (by linarith) hc))).symm⟩)

variable {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-- **Cut-off functions whose supports at the free punctures lie away from the necks** exist. -/
theorem exists_cuts_free [Fintype W.Γ] (𝓕 : B.PunctureFrames A) : ∃ 𝒞 : Cuts 𝓕 hB hℓ m, (∀ i, tsupport (𝒞.χ ((N.freeEnds w).f i)).χ ⊆ (a.shr N.isOpen_away).τ.target) ∧ ∀ i, tsupport (𝒞.C ((N.freeEnds w).f i)).χ.χ ⊆ (a.shr N.isOpen_away).τ.target := by
  classical
  obtain ⟨𝒞, h⟩ := exists_cuts (hB := hB) (hℓ := hℓ) (m := m) 𝓕 (N := fun x => if x.1 ∈ (a.shr N.isOpen_away).τ.target then (a.shr N.isOpen_away).τ.target else univ) fun x => by
    split_ifs with hx
    · exact (a.shr N.isOpen_away).τ.open_target.mem_nhds hx
    · exact univ_mem
  have t : ∀ i, ((N.freeEnds w).f i).1 ∈ (a.shr N.isOpen_away).τ.target := fun i => (N.freeEnds w).eq i ▸ (a.shr N.isOpen_away).τ.map_source ((N.freeEnds w).mem i)
  exact ⟨𝒞, fun i => (h _).1.trans (if_pos (t i)).subset, fun i => (h _).2.trans (if_pos (t i)).subset⟩

end Ends

/-! ## 2. The gluing maps -/

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {n : ℕ} {V : Fin n → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : Fin n → ℝ} {N : NeckSurf a Φ J R} (w : N.Wide) {ℓ m : ℕ} {δ : Fin n → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1} {μ : Fin n → (ℝ → ℝ) → ℝ} (hl : ∀ i, IsAverage (b := Mdl.bas (V i)) (S i).2.2 (lam i) (μ i)) (hR : ∀ i, 7 ≤ R i)

/-- **The operators `N_{S_i}` with the constants**, for all necks. -/
abbrev antiAll (hS0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (k : ℕ) : FredholmOp (Anti J S (k + 1) hδ) (AntiF V k hδ) :=
  piF fun i => antiOp (Mdl.bas (V i)) k (hδ i) (S i).2.2 (hS0 i) (gap i) (S i).2.1

variable (N hδ hB hB' hℓ eδ hM) in
include w hl hR in
/-- **The gluing maps for a surface with necks**: `β`, `b` are the constants as sections and their values, `T` and `T'` the gluing maps of the sections and of the forms. They are local away from the necks, and for every map `c` they compare the operator on `X` with the columns `c` with the operator on `X'` and the operators `N_{S_i}` with the constants. -/
theorem exists_gluing (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (h1 : ∀ i, (Φ true i).loop = S i) (h2 : ∀ i, (Φ false i).loop = (S i).neg) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U)
    (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) :
    ∃ (β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (b : X.S → Csts J S →ₗ[ℝ] F) (T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ)
      (T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ), N.CstFields hB hℓ S β b ∧ (∀ y ∈ N.away, ∀ k, b y k = 0) ∧ N.GlueS hδ hB hB' hℓ eδ hM lam β T ∧ N.GlueF hδ hℓ eδ hM T' ∧ LocalS (a.shr N.isOpen_away) hℓ T (evC hB hℓ b) ∧ LocalF (a.shr N.isOpen_away) hℓ T' ∧
      (∀ (h : IsCxMatched B) (jK : ∀ i, kerLoops (J i) (S i).1 →L[ℝ] kerLoops (J i) (S i).1), (∀ i a t, (jK i a).1 t = (J i).J (a.1 t)) → ∀ k : Csts J S, β (fun i => jK i (k i)) = secJ m hB h (hℓ.trans (Nat.le_succ ℓ)) (β k)) ∧
      ∀ c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m, Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') (antiAll (J := J) (hδ := hδ) (S := S) h0 gap (ℓ + m))) := by
  obtain ⟨β, b1, b2, b3⟩ := N.exists_isCst hδ hB hℓ eδ S w.sep
  obtain ⟨b, b4, b5⟩ := b1.exists_cstFields
  obtain ⟨T, hT⟩ := exists_glueS (N := N) hδ hB hB' hℓ eδ hM lam hR hl b4
  obtain ⟨T', hT'⟩ := N.exists_glueF' B' hδ hℓ eδ hM
  have b6 : ∀ y ∈ N.away, ∀ k, b y k = 0 := fun y hy k => by
    have hy' := mem_away.1 hy
    rw [b5 y (fun c i h => hy' c i (subset_closure (cap_anti (by linarith) h))) k, b2 k y fun c i h => hy' c i (subset_closure h)]
  exact ⟨β, b, T, T', b4, b6, hT, hT', hT.localS hR hl N.isOpen_away N.disjoint_away b4 b6, hT'.localF hR N.isOpen_away N.disjoint_away, b3, fun c => near_piF hB hB' _ hM N hR hA h1 h2 hA' hT hT' hE hE' h0 gap c⟩

/-! ## 3. The orientation at the free ends -/

variable [DecidableEq W.Γ] [Fintype W.Γ] [DecidableEq W'.Γ] [Fintype W'.Γ] {𝓕 : B.PunctureFrames A} {𝒞 : Cuts 𝓕 hB hℓ m} {h : IsCxMatched B} {h' : IsCxMatched B'} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U}
  {h0 : ∀ i, 0 < δ i} {gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0}

omit w in
theorem isIso_antiAll : IsIso (antiAll (J := J) (hδ := hδ) (S := S) h0 gap (ℓ + m)) := isIso_piF fun i => isIso_antiOp (hs := (S i).2.2) (h0 i) (gap i) (S i).2.1

include hl hR in
/-- **The orientation glued along the necks is the orientation of `X'`**, `IsSurfOr.free` for a surface with necks: `r` is an orientation of the operator on `X`, given by the orientations `u` at the free punctures `l` and by an orientation `r₀` at the punctures of the pairs. The hypothesis `neck` is the statement for the operators with the loop `0` at the free punctures. -/
theorem GlueS.isSurfOr {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {b : X.S → Csts J S →ₗ[ℝ] F} (hb : N.CstFields hB hℓ S β b) (hb0 : ∀ y ∈ N.away, ∀ k, b y k = 0)
    {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ} {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ}
    (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hT' : N.GlueF hδ hℓ eδ hM T') {c : Csts J S →L[ℝ] (B.sp ℓ hℓ) m} (near : Near T T' (colsOp c (crF m hB hℓ hA hE)) (prodOp (crF m hB' hℓ hA' hE') (antiAll (J := J) (hδ := hδ) (S := S) h0 gap (ℓ + m))))
    (c1 : ∀ i, tsupport (𝒞.χ ((N.freeEnds w).f i)).χ ⊆ (a.shr N.isOpen_away).τ.target) (c2 : ∀ i, tsupport (𝒞.C ((N.freeEnds w).f i)).χ.χ ⊆ (a.shr N.isOpen_away).τ.target)
    (κ : Or (zK (Csts J S))) {u : EndOrs 𝓕 m ℓ} {l₀ : List W.Γ} {r₀ : Or ((surfEx 𝒞 hA hE).T N.neckΓ)} (hr₀ : EndExchange.Glued (surfStart 𝒞 h hA hE u) l₀ N.neckΓ r₀)
    (neck : totGlueOr ((N.freeEnds w).base_of_full c1 c2 (hT.localS hR hl N.isOpen_away N.disjoint_away hb hb0) (hT'.localF hR N.isOpen_away N.disjoint_away) (free_notMem w) (union_free w) near) isIso_antiAll (colsOr c κ r₀) = (surfStart ((N.freeEnds w).cuts 𝒞 c1 c2 hB') h' hA' hE' ((N.freeEnds w).ends hℓ u)).c)
    {l : List W'.Γ} (hl' : ∀ i, i ∈ l) {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u (l.map (N.freeEnds w).f ++ l₀) r) (𝒞' : Cuts ((N.freeEnds w).frames 𝓕) hB' hℓ m) :
    IsSurfOr 𝒞' h' hA' hE' ((N.freeEnds w).ends hℓ u) l (totGlueOr near isIso_antiAll (colsOr c κ r)) :=
  IsSurfOr.free_of_full (N.freeEnds w) c1 c2 (hT.localS hR hl N.isOpen_away N.disjoint_away hb hb0) (hT'.localF hR N.isOpen_away N.disjoint_away) (free_notMem w) (union_free w) near isIso_antiAll κ hr₀ neck hl' hr 𝒞'

end NeckSurf

end SFT.Orientation
