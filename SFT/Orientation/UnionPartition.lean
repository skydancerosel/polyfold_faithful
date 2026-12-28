import SFT.Orientation.UnionSplitPart
import SFT.Orientation.CentreFloorIso

/-!
# A part of a building without interfaces, as a part of the surface with its punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4.

Let `B` be a building with one floor and `C` a building which agrees with `B` along an embedding `j`: `C` is a union of components of `B`.

* `BuildingData.Agree.parts`: the partition of the surface of `B` into the image of `j` and the other components.
* `BuildingData.Agree.exists_partIso`: the first part is isomorphic to the surface of `C`, and the punctures and weights correspond to each other.
* `CentreSetup.IsRestrPair`: the values, the variation and the form at the building `C` are the restrictions of those at `B`.
* **`CentreSetup.partRel_of_agree`**: if this holds for `t`, `T t` and `t'`, `T' t'`, then the hypothesis `CentreSetup.PartRel` of `CentreSetup.exists_isSplit` holds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The partition -/

section Parts

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {j : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **The partition of a building with one floor** into the image of `j` and the other components. -/
def BuildingData.Agree.parts (h : BuildingData.Agree j C B 0) (h0 : B.top = 0) (hB : B.IsBuilding 3 (δ.δ 0).δ) : (endSystem δ hB).Partition Bool where
  U b := cond b ⟨range j, h.emb.isClopen_range.isOpen⟩ ⟨(range j)ᶜ, h.emb.isClopen_range.compl.isOpen⟩
  closed b := by
    cases b
    · exact h.emb.isClopen_range.compl.isClosed
    · exact h.emb.isClopen_range.isClosed
  sat b x y hxy hx := by
    have h1 : ∀ x y, s(x, y) ∈ (endSystem δ hB).D → x ∈ range j → y ∈ range j := by
      rintro _ y hxy ⟨x, rfl⟩
      refine h.node_mem x y ⟨hxy.1, ?_⟩
      have h2 := hB.floor_le (j x)
      have h3 := hB.floor_le y
      omega
    cases b
    · exact fun hy => hx (h1 y x (Sym2.eq_swap ▸ hxy) hy)
    · exact h1 x y hxy hx
  cover x := by
    by_cases hx : x ∈ range j
    · exact ⟨true, hx, fun b hb => by cases b; exacts [(hb hx).elim, rfl]⟩
    · exact ⟨false, hx, fun b hb => by cases b; exacts [rfl, (hx hb).elim]⟩

variable (h : BuildingData.Agree j C B 0) (h0 : B.top = 0) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hC : C.IsBuilding 3 (δ.δ 0).δ)

theorem BuildingData.Agree.mem_parts_true {x : (NodedSurface.sigma Y).S} : x ∈ (h.parts h0 hB).U true ↔ x ∈ range j := Iff.rfl

theorem BuildingData.Agree.mem_parts_false {x : (NodedSurface.sigma Y).S} : x ∈ (h.parts h0 hB).U false ↔ x ∉ range j := Iff.rfl

/-- The part `true` is a part of the building. -/
theorem BuildingData.Agree.isPartOf_parts : IsPartOf (J := J) ((h.parts h0 hB).sys true) (bld hB) ((h.parts h0 hB).val true) where
  emb := isEmb_pval _ ((h.parts h0 hB).closed true)
  tm _ _ := tm_pval _ _
  nodes _ _ := Iff.rfl
  Γ _ := Iff.rfl
  D _ _ := Iff.rfl
  w _ _ := rfl

/-- **The part `true` is isomorphic to the surface of `C`**, over the embedding `j`. -/
theorem BuildingData.Agree.exists_partIso : ∃ τ : ((h.parts h0 hB).surf true).Iso (NodedSurface.sigma Y'), (∀ z, j (τ.φ z) = (h.parts h0 hB).val true z) ∧ CompatOn τ ((h.parts h0 hB).sys true) (endSystem δ hC) := by
  have hr : range (fun z => (Building.Iso.refl (bld hB)).φ.φ ((h.parts h0 hB).val true z)) = range fun y => (Building.Iso.refl (bld hB)).φ.φ (j y) := by
    ext x
    exact ⟨fun ⟨z, hz⟩ => hz ▸ (pval_mem (hU := (h.parts h0 hB).closed true) z : _ ∈ range j), fun hx => exists_pval (hU := (h.parts h0 hB).closed true) hx⟩
  obtain ⟨τ, hτ⟩ := (h.isPartOf_parts (J := J) h0 hB).exists_iso (v := bld hC) (γ := bld hB) h (Building.Iso.refl _) (Building.Iso.refl _) hr
  have hc := (h.isPartOf_parts (J := J) h0 hB).compatOn (v := bld hC) (γ := bld hB) h hτ (Building.Iso.refl _)
  exact ⟨τ, hτ, ⟨hc.Γ, hc.D, hc.w⟩⟩

variable {h h0 hB hC} {τ : ((h.parts h0 hB).surf true).Iso (NodedSurface.sigma Y')} (hτ : ∀ z, j (τ.φ z) = (h.parts h0 hB).val true z)
include hτ

/-- The differential of `j` along the isomorphism. -/
theorem BuildingData.Agree.tm_partIso (z) (t : E2) : tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j (τ.φ z) (τ.D z t) = t := by
  have h1 := h.emb.tm_comp (isEmb_iso τ) z t
  have h2 : (fun z => j (τ.φ z)) = (h.parts h0 hB).val true := funext hτ
  refine h1.symm.trans ((congrArg (fun φ : ((h.parts h0 hB).surf true).S → (NodedSurface.sigma Y).S => tm ((h.parts h0 hB).surf true) (NodedSurface.sigma Y) φ z t) h2).trans (tm_pval _ _))

theorem BuildingData.Agree.a_partIso (z) : B.a ((h.parts h0 hB).val true z) = C.a (τ.φ z) := (congrArg B.a (hτ z)).symm.trans (h.a _).symm

theorem BuildingData.Agree.u_partIso (z) : B.u ((h.parts h0 hB).val true z) = C.u (τ.φ z) := (congrArg B.u (hτ z)).symm.trans (h.u _).symm

/-- The special points correspond to each other. -/
theorem BuildingData.Agree.special_partIso : τ.φ ⁻¹' C.special = (h.parts h0 hB).val true ⁻¹' B.special := by
  ext z
  exact (h.special hB.floor_node (τ.φ z)).symm.trans (iff_of_eq (congrArg (· ∈ B.special) (hτ z)))

/-- **The restriction of a variation.** If `A'` on the surface of `C` is the restriction of `A` along `j`, then the restriction of `A` to the first part is `A'`, read by the isomorphism. -/
theorem BuildingData.Agree.pull_partIso [Fintype (endSystem δ hB).Γ] [∀ i, Fintype ((h.parts h0 hB).sys i).Γ] (pt : ∀ i, ((h.parts h0 hB).surf i).S) {A : Omega01 (NodedSurface.sigma Y).j} {A' : Omega01 (NodedSurface.sigma Y').j}
    (hA : ∀ y v, tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j y (A'.val y v) = A.val (j y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j y v)) :
    ((h.parts h0 hB).emb pt true).pullΩ ((isoHol (NodedSurface.Iso.refl (NodedSurface.sigma Y))).pullΩ A) = (isoHol τ).pullΩ A' :=
  Omega01.ext fun z v => τ.D_injective z (h.emb.tm_injective (τ.φ z) (by
    have e2 := congrArg (fun L : E2 →L[ℝ] E2 => L v) ((h.parts h0 hB).pull_val pt ((isoHol (NodedSurface.Iso.refl (NodedSurface.sigma Y))).pullΩ A) true z)
    have e3 : ((isoHol (NodedSurface.Iso.refl (NodedSurface.sigma Y))).pullΩ A).val ((h.parts h0 hB).val true z) v = A.val ((h.parts h0 hB).val true z) v := by
      have h1 := D_pullΩ (e := NodedSurface.Iso.refl (NodedSurface.sigma Y)) A ((h.parts h0 hB).val true z) v
      rw [NodedSurface.Iso.D_refl] at h1
      exact h1
    have e4 := hA (τ.φ z) (τ.D z v)
    rw [h.tm_partIso hτ z v, hτ z] at e4
    exact (h.tm_partIso hτ z _).trans (e2.trans (e3.trans (e4.symm.trans (congrArg (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) j (τ.φ z)) (D_pullΩ (e := τ) A' z v)).symm)))))

end Parts

/-! ## 2. The restriction of the tangent vectors and of the forms -/

section Rel

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ}

/-- A shift in the direction `∂_a` does not leave the tangent space. -/
theorem aP_add_shift (𝒜 : Ambient J Φ) (q : Q) {w : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Φ q) w = w) (r : ℝ) : 𝒜.aP (Φ q) (w + (r, 0)) = w + (r, 0) := by
  have h1 := aP_tan 𝒜 q r (0 : E)
  rw [map_zero] at h1
  rw [map_add, hw, h1]

/-- **Two changes of the embedding**, with a shift in between. -/
theorem tanG_shift_trans {X X₁ : NodedSurface} {W : EndSystem X} {u : X.S → Q} {u' : X₁.S → Q} (𝒜 : Ambient J Φ) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {e : X.Iso X₁} (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))
    {y : X.S} (hy : y ∉ W.pts) {w : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Φ (u y)) w = w) {X₂ : NodedSurface} {u₂ : X₂.S → Q} {e₂ : X₂.Iso X₂} {y₂ : X₂.S} (h₂ : u₂ (e₂.φ y₂) = u y) (r : ℝ) :
    tanG e ℬ ℬ' u' y (tanG e₂ 𝒜 ℬ u₂ y₂ w + (r, 0)) = tanG e 𝒜 ℬ' u' y (w + (r, 0)) := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) w
  rw [hw] at hv
  have e1 : tanG e₂ 𝒜 ℬ u₂ y₂ w = (w.1, tanMap E Ψ (u y) v) := by
    have h3 := tanG_apply' (e := e₂) (u' := u₂) 𝒜 ℬ y₂ w.1 v
    rw [h₂, ← hv] at h3
    exact h3
  have e2 : w + (r, 0) = (w.1 + r, tanMap E Φ (u y) v) := by
    conv_lhs => rw [hv]
    exact Prod.ext rfl (add_zero _)
  have e3 : ((w.1, tanMap E Ψ (u y) v) : ℝ × (κ → ℝ)) + (r, 0) = (w.1 + r, tanMap E Ψ (u y) v) := Prod.ext rfl (add_zero _)
  rw [e1, e2, e3, tanG_apply ℬ ℬ' hu hy, tanG_apply 𝒜 ℬ' hu hy]

/-- **The restriction of the forms to the first part.** The form `ζ` with the values `g` and the form `ζ'` on the first part with the values `g'`, where `g'` is the restriction of `g`: then `ζ'` is the first component of `ζ`. -/
theorem formU_symm_fst_eq {X X₂ : NodedSurface} {W : EndSystem X} [Fintype W.Γ] [DecidableEq W.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] (𝒜 : Ambient J Φ) (hm : W.IsSmoothCylMap J.Jtilde a u)
    {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {τ : (𝒰.surf true).Iso X₂} {u' : X₂.S → Q} (hu : ∀ z, u (𝒰.val true z) = u' (τ.φ z))
    {g : X.S → E2 →L[ℝ] ℝ × (κ → ℝ)} {g' : X₂.S → E2 →L[ℝ] ℝ × (κ' → ℝ)} (hg : ∀ z ∉ (𝒰.sys true).pts, ∀ v, g' (τ.φ z) (τ.D z v) = tanG τ ℬ ℬ' u' z (g (𝒰.val true z) v))
    {ζ : ((mapBundle 𝒜 hm).sp 2 (le_refl 2)) 0} {ζ' : ((mapBundle 𝒜 (𝒰.restr_map hm true)).sp 2 (le_refl 2)) 0} (hζ : ∀ z ∉ W.pts, ∀ v, g ((NodedSurface.Iso.refl X).φ z) ((NodedSurface.Iso.refl X).D z v) = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u z ((mapBundle 𝒜 hm).ev (le_refl 2) 0 z ζ v))
    (hζ' : ∀ z ∉ (𝒰.sys true).pts, ∀ v, g' (τ.φ z) (τ.D z v) = tanG τ 𝒜 ℬ' u' z ((mapBundle 𝒜 (𝒰.restr_map hm true)).ev (le_refl 2) 0 z ζ' v)) : (((isSplit_map 𝒜 hm 𝒰).formU (le_refl 2) 0).symm ζ).1 = ζ' := by
  refine (mapBundle 𝒜 (𝒰.restr_map hm true)).ev_inj fun z => ?_
  by_cases hz : z ∈ (𝒰.sys true).pts
  · exact (((mapBundle 𝒜 (𝒰.restr_map hm true)).ev_mem_forms _).1.zero z hz).trans (((mapBundle 𝒜 (𝒰.restr_map hm true)).ev_mem_forms _).1.zero z hz).symm
  · have hz' : 𝒰.val true z ∉ W.pts := fun h1 => hz ((pts_restr (𝒰.sat true)).2 h1)
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := (isSplit_map 𝒜 hm 𝒰).formS_apply (m := 0) (le_refl 2) (boolE (fun i => ((mapBundle 𝒜 (𝒰.restr_map hm i)).sp 2 (le_refl 2)) 0) (((isSplit_map 𝒜 hm 𝒰).formU (le_refl 2) 0).symm ζ)) true z
    have e2 : (mapBundle 𝒜 hm).ev (le_refl 2) 0 (𝒰.val true z) ζ = (mapBundle 𝒜 (𝒰.restr_map hm true)).ev (le_refl 2) 0 z (((isSplit_map 𝒜 hm 𝒰).formU (le_refl 2) 0).symm ζ).1 :=
      (congrArg ((mapBundle 𝒜 hm).ev (le_refl 2) 0 (𝒰.val true z)) (((isSplit_map 𝒜 hm 𝒰).formU (le_refl 2) 0).apply_symm_apply ζ)).symm.trans e1
    have p1 : 𝒜.aP (Φ (u (𝒰.val true z))) ((mapBundle 𝒜 hm).ev (le_refl 2) 0 (𝒰.val true z) ζ v) = (mapBundle 𝒜 hm).ev (le_refl 2) 0 (𝒰.val true z) ζ v := ((mapBundle 𝒜 hm).ev_mem_forms ζ).1.proj hz' v
    have p2 : ∀ ξ, 𝒜.aP (Φ (u (𝒰.val true z))) ((mapBundle 𝒜 (𝒰.restr_map hm true)).ev (le_refl 2) 0 z ξ v) = (mapBundle 𝒜 (𝒰.restr_map hm true)).ev (le_refl 2) 0 z ξ v := fun ξ => ((mapBundle 𝒜 (𝒰.restr_map hm true)).ev_mem_forms ξ).1.proj hz v
    have e4 := tanG_shift_trans (W := 𝒰.sys true) (u := fun z => u (𝒰.val true z)) 𝒜 ℬ ℬ' (fun z _ => hu z) hz p1 (e₂ := NodedSurface.Iso.refl X) (u₂ := u) (y₂ := 𝒰.val true z) rfl 0
    rw [show ((0 : ℝ), (0 : κ → ℝ)) = 0 from rfl, show ((0 : ℝ), (0 : ι → ℝ)) = 0 from rfl, add_zero, add_zero] at e4
    have e5 := (hζ' z hz v).symm.trans ((hg z hz v).trans ((congrArg (tanG τ ℬ ℬ' u' z) ((congrArg (fun L : E2 →L[ℝ] E2 => g (𝒰.val true z) (L v)) (NodedSurface.Iso.D_refl (𝒰.val true z))).symm.trans (hζ _ hz' v))).trans (e4.trans (congrArg (tanG τ 𝒜 ℬ' u' z) (DFunLike.congr_fun e2 v)))))
    exact (tanG_injOn (W := 𝒰.sys true) (u := fun z => u (𝒰.val true z)) (hu := fun z _ => hu z) (𝒜 := 𝒜) (𝒜' := ℬ') (e := τ) hz (p2 _) (p2 _) e5).symm

/-- **The restriction of the values to the first part**, with a shift. -/
theorem values_shift_part {X X₂ : NodedSurface} {W : EndSystem X} {u : X.S → Q} {𝒰 : W.Partition Bool} (𝒜 : Ambient J Φ)
    {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {τ : (𝒰.surf true).Iso X₂} {u' : X₂.S → Q} (hu : ∀ z, u (𝒰.val true z) = u' (τ.φ z))
    (g : X.S → ℝ × (κ → ℝ)) (g' : X₂.S → ℝ × (κ' → ℝ)) {φ : X.S → ℝ × (ι → ℝ)} {r : ℝ} (hg : ∀ z ∉ (𝒰.sys true).pts, g' (τ.φ z) = tanG τ ℬ ℬ' u' z (g (𝒰.val true z) + (r, 0)))
    (hw : ∀ z ∉ W.pts, 𝒜.aP (Φ (u z)) (φ z) = φ z ∧ g z = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u z (φ z)) :
    ∀ z ∉ (𝒰.sys true).pts, 𝒜.aP (Φ (u (𝒰.val true z))) (φ (𝒰.val true z) + (r, 0)) = φ (𝒰.val true z) + (r, 0) ∧ g' (τ.φ z) = tanG τ 𝒜 ℬ' u' z (φ (𝒰.val true z) + (r, 0)) := fun z hz => by
  obtain ⟨h1, h2⟩ := hw _ fun h1 => hz ((pts_restr (𝒰.sat true)).2 h1)
  exact ⟨aP_add_shift 𝒜 _ h1 r, (hg z hz).trans ((congrArg (fun w => tanG τ ℬ ℬ' u' z (w + (r, 0))) h2).trans
    (tanG_shift_trans (W := 𝒰.sys true) (u := fun z => u (𝒰.val true z)) 𝒜 ℬ ℬ' (fun z _ => hu z) hz h1 (e₂ := NodedSurface.Iso.refl X) (u₂ := u) (y₂ := 𝒰.val true z) rfl r))⟩

/-- `formU_symm_fst_eq` for forms `η`, `η'` on the two surfaces. -/
theorem formU_symm_fst_eq_of_ev {X X₂ : NodedSurface} {W : EndSystem X} {W₂ : EndSystem X₂} [Fintype W.Γ] [DecidableEq W.Γ] [Fintype W₂.Γ] [DecidableEq W₂.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] (𝒜 : Ambient J Φ) (hm : W.IsSmoothCylMap J.Jtilde a u)
    {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {Ψ : Q → κ → ℝ} {Ψ' : Q → κ' → ℝ} (ℬ : Ambient J Ψ) (ℬ' : Ambient J Ψ') {τ : (𝒰.surf true).Iso X₂} {a' : X₂.S → ℝ} {u' : X₂.S → Q} (hm' : W₂.IsSmoothCylMap J.Jtilde a' u') (hu : ∀ z, u (𝒰.val true z) = u' (τ.φ z))
    (η : ((mapBundle ℬ hm).sp 2 (le_refl 2)) 0) (η' : ((mapBundle ℬ' hm').sp 2 (le_refl 2)) 0)
    (hg : ∀ z ∉ (𝒰.sys true).pts, ∀ v, (mapBundle ℬ' hm').ev (le_refl 2) 0 (τ.φ z) η' (τ.D z v) = tanG τ ℬ ℬ' u' z ((mapBundle ℬ hm).ev (le_refl 2) 0 (𝒰.val true z) η v))
    {ζ : ((mapBundle 𝒜 hm).sp 2 (le_refl 2)) 0} {ζ' : ((mapBundle 𝒜 (𝒰.restr_map hm true)).sp 2 (le_refl 2)) 0} (hζ : ∀ z ∉ W.pts, ∀ v, (mapBundle ℬ hm).ev (le_refl 2) 0 ((NodedSurface.Iso.refl X).φ z) η ((NodedSurface.Iso.refl X).D z v) = tanG (NodedSurface.Iso.refl X) 𝒜 ℬ u z ((mapBundle 𝒜 hm).ev (le_refl 2) 0 z ζ v))
    (hζ' : ∀ z ∉ (𝒰.sys true).pts, ∀ v, (mapBundle ℬ' hm').ev (le_refl 2) 0 (τ.φ z) η' (τ.D z v) = tanG τ 𝒜 ℬ' u' z ((mapBundle 𝒜 (𝒰.restr_map hm true)).ev (le_refl 2) 0 z ζ' v)) : (((isSplit_map 𝒜 hm 𝒰).formU (le_refl 2) 0).symm ζ).1 = ζ' :=
  formU_symm_fst_eq 𝒜 hm ℬ ℬ' hu (g := fun y => (mapBundle ℬ hm).ev (le_refl 2) 0 y η) (g' := fun y => (mapBundle ℬ' hm').ev (le_refl 2) 0 y η') hg hζ hζ'

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {x' : R.S.A.X.PObj.Level 1} {hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet} (S' : CentreSetup R 𝔉 bp hys') {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')}
  (𝒜 : Ambient J Φ) {j : S'.T.i.X.Srf.S → S.T.i.X.Srf.S} {h : BuildingData.Agree j S'.T.i.X.B S.T.i.X.B 0} {h0 : S.T.i.X.B.top = 0} {τ : ((h.parts h0 S.T.i.X.hB).surf true).Iso S'.T.i.X.Srf}

/-- **The variables of `t'` are those of `t` along `j`**, up to a shift, and the forms of `k'` are those of `k`. This is the restriction of tangent vectors and of vectors of the fibre to the building `C`. -/
structure CentreSetup.IsRestrPair (j : S'.T.i.X.Srf.S → S.T.i.X.Srf.S) (h : BuildingData.Agree j S'.T.i.X.B S.T.i.X.B 0) (h0 : S.T.i.X.B.top = 0) (τ : ((h.parts h0 S.T.i.X.hB).surf true).Iso S'.T.i.X.Srf) (t : ↥p.T) (t' : ↥p'.T) (k : ↥p.K) (k' : ↥p'.K) : Prop where
  vals : ∀ w₁ : DomX S.T.i.X S.𝒜 S.h, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w₁ →
      ∃ w' : DomX S'.T.i.X S'.𝒜 S'.h, IsVarOf S'.D₀ ((p'.transferT (S'.T.centrePt S'.T.mem hys') t' : ↥(S'.T.centrePt S'.T.mem hys').T) : (S'.T.centrePt S'.T.mem hys').c.φ.model.E 0) w' ∧
        (∃ r : ℝ, ∀ z ∉ ((h.parts h0 S.T.i.X.hB).sys true).pts, fullEv 0 (isMatched_mapBundle S'.𝒜 S'.h) (S'.D₀.fields S'.𝒜 S'.h) (le_refl 2) (τ.φ z) w'.2 = tanG τ S.𝒜 S'.𝒜 S'.T.i.X.B.u z (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) ((h.parts h0 S.T.i.X.hB).val true z) w₁.2 + (r, 0))) ∧
        ∀ y v, tm S'.T.i.X.Srf S.T.i.X.Srf j y ((S'.T.i.X.𝓕.domainVar.A w'.1).val y v) = (S.T.i.X.𝓕.domainVar.A w₁.1).val (j y) (tm S'.T.i.X.Srf S.T.i.X.Srf j y v)
  forms : ∀ z ∉ ((h.parts h0 S.T.i.X.hB).sys true).pts, ∀ v, (mapBundle S'.𝒜 S'.h).ev (le_refl 2) 0 (τ.φ z) (readK p' (p' := S'.T.centrePt S'.T.mem hys') (S'.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k') (τ.D z v) =
      tanG τ S.𝒜 S'.𝒜 S'.T.i.X.B.u z ((mapBundle S.𝒜 S.h).ev (le_refl 2) 0 ((h.parts h0 S.T.i.X.hB).val true z) (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k) v)

set_option maxHeartbeats 1600000 in
-- the types of the choices are large
/-- **The restriction to the building `C`.** If `Rel t t'` gives that `t'` and `T' t'` are the restrictions of `t` and `T t`, then `Rel` has the properties of `CentreSetup.PartRel` for the partition into `C` and the other components. -/
theorem CentreSetup.partRel_of_agree [∀ i, Fintype ((h.parts h0 S.T.i.X.hB).sys i).Γ] [∀ i, DecidableEq ((h.parts h0 S.T.i.X.hB).sys i).Γ] (hτ : ∀ z, j (τ.φ z) = (h.parts h0 S.T.i.X.hB).val true z) (pt : ∀ i, ((h.parts h0 S.T.i.X.hB).surf i).S)
    {T : ↥p.T →L[ℝ] ↥p.K} {T' : ↥p'.T →L[ℝ] ↥p'.K} {Rel : ↥p.T → ↥p'.T → Prop} (total : ∀ t, ∃ t', Rel t t') (hr : ∀ t t', Rel t t' → CentreSetup.IsRestrPair S S' j h h0 τ t t' (T t) (T' t')) :
    CentreSetup.PartRel S 𝒜 (NodedSurface.Iso.refl S.T.i.X.Srf) S.h S' (h.parts h0 S.T.i.X.hB) τ pt T T' Rel where
  total := total
  reads t t' hrel φ A hφ := Exists.elim hφ fun w₁ H => Exists.elim ((hr t t' hrel).vals w₁ H.1) fun w' G => Exists.elim G.2.1 fun r hr' =>
    ⟨r, w', G.1, (congrArg (((h.parts h0 S.T.i.X.hB).emb pt true).pullΩ) H.2.1).trans (h.pull_partIso hτ pt G.2.2),
      values_shift_part 𝒜 S.𝒜 S'.𝒜 (h.u_partIso hτ) (fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) y w₁.2) (fun y => fullEv 0 (isMatched_mapBundle S'.𝒜 S'.h) (S'.D₀.fields S'.𝒜 S'.h) (le_refl 2) y w'.2) hr' H.2.2⟩
  op t t' hrel ζ ζ' hζ hζ' := by
    have key := formU_symm_fst_eq_of_ev (X := S.T.i.X.Srf) (X₂ := S'.T.i.X.Srf) (W := endSystem δ S.T.i.X.hB) (W₂ := endSystem δ S'.T.i.X.hB) (𝒰 := h.parts h0 S.T.i.X.hB) (a := S.T.i.X.B.a) (u := S.T.i.X.B.u) (a' := S'.T.i.X.B.a) (u' := S'.T.i.X.B.u) (τ := τ) 𝒜 S.h S.𝒜 S'.𝒜 S'.h (h.u_partIso hτ) _ _ (hr t t' hrel).forms (ζ := ζ) (ζ' := ζ')
    unfold CentreSetup.IsReadK at hζ hζ'
    with_reducible exact key hζ hζ'

end Rel

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["parts", "isPartOf_parts", "exists_partIso", "pull_partIso", "tanG_shift_trans", "formU_symm_fst_eq", "formU_symm_fst_eq_of_ev", "values_shift_part", "IsRestrPair", "vals", "forms", "partRel_of_agree"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
