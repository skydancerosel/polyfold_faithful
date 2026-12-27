import SFT.Perturbation.PieceFormsBundleChange
import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.DecompositionOneChart
import SFT.Perturbation.DecompositionPieceIso
import SFT.Perturbation.ProductFormulaPart
import SFT.Perturbation.DecompositionExists
import SFT.Building.BundlePolyfold

/-!
# One chart at `p` is sufficient for the transport of forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3, 12.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the consistent perturbations, D1.7 (κ4).

Let `X₁` be a full chart at `p`, and `X` another one, with the transition `f : X → X₁` and the isomorphisms `F_x : Ψ(x) → Ψ₁(f(x))`. If `κ_b`, `A_b` are the maps for `X₁`, then `κ_b ∘ f` and `x ↦ B(f(x)) ∘ A_b(f(x))` are maps for `X`, where `B(y)` is the transition on the bundle of forms over `f⁻¹`.
The decomposition of `Ψ(x)` is `F_x⁻¹ ∘ Θ`; the isomorphism may shift the floors separately, and since every piece lies in one floor this changes only the shifts of the pieces.

* `FormData.Represents.formOf`: operators which represent an isomorphism, in terms of the forms along the buildings.
* `Decomposition.IsPushForm.along`: the forms on the pieces and the form on the building, along an isomorphism.
* `HasPieceFormsAt`, **`hasPieceForms_of_chart`**: `HasPieceForms` follows from the statement for one full chart `X₁`, one isomorphism `Φ₁` and one choice of the data for the bundle.
* **`exists_onePieceFormInput`**: every building is the centre of a full chart with the data of the bundle of forms, for which the families of the pieces exist.
* **`hasPieceForms_of_pieceInput`**: so `HasPieceForms` for all buildings follows from `HasPieceFormsAt` for these charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. Forms along isomorphisms -/

/-- **Operators which represent an isomorphism carry the forms along the buildings.** -/
theorem ChartData.FormData.Represents.formOf {X X' : ChartData δ} {D : X.FormData} {D' : X'.FormData} {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} {Φ : Building.Iso (X.glued p hp) (X'.glued p' hp')} {A : X.Fm 0 →L[ℝ] X'.Fm 0}
    (hA : FormData.Represents D D' Φ A) {ξ : X.Fm 0} (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) : ∃ h : A ξ ∈ D'.model.fib ⟨p', hp'⟩, D'.formOf ⟨p', hp'⟩ (A ξ) h = Φ.actCLE (D.formOf ⟨p, hp⟩ ξ hξ) := by
  obtain ⟨h1, h2⟩ := hA ⟨ξ, by rw [ScBanach.levelSub_zero]; exact hξ⟩
  exact ⟨by rwa [ScBanach.levelSub_zero] at h1, ULift.ext _ _ h2⟩

section Along

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α γ : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d β γ} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)}

/-- **The push-forward of forms along an isomorphism** `F : α ≅ γ`: if `D'` has the same discs as `D` and `Θ' = F ∘ Θ`, then the form `F_* θ` is the push-forward for `D'`. -/
theorem Decomposition.IsPushForm.along {b : K} {ℓ : ℝ} {η : (β b).Forms} {θ : α.Forms} (h : D.IsPushForm b ℓ η θ) (hD : D.IsExact N) (hL : 0 < L) (hℓ : ℓ ≤ L) (F : Building.Iso α γ) (hφ : D'.φ = D.φ) (hΘ : ∀ y, D'.Θ y = F.φ.φ (D.Θ y)) :
    D'.IsPushForm b ℓ η (F.actCLE θ) := by
  have hdep : ∀ M, D'.depthLE M b = D.depthLE M b := fun M => by unfold Decomposition.depthLE; rw [hφ]
  have hcore : D'.core b = D.core b := hdep L
  have key : ∀ y ∈ D.core b, ∀ w, (F.actCLE θ).eval (D'.Θ ⟨b, y⟩) (tm (β b).dom γ.dom (fun y => D'.Θ ⟨b, y⟩) y w) = θ.eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y w) := fun y hy w => by
    have h1 := hD.isLocalHolIso hL (Decomposition.core_shallow (by linarith) hy)
    have h2 : (fun y => D'.Θ ⟨b, y⟩) = fun y => F.φ.φ (D.Θ ⟨b, y⟩) := funext fun y => hΘ _
    have h3 : tm (β b).dom γ.dom (fun y => D'.Θ ⟨b, y⟩) y w = tm α.dom γ.dom F.φ.φ (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y w) := by
      rw [h2]; exact tm_comp (F.φ.φ.contMDiff.mdifferentiableAt (by simp)) h1.mdifferentiableAt w
    rw [h3, hΘ]; exact Building.Iso.corr_act F θ _ _
  refine ⟨fun y hy v => ?_, fun y hy => ?_, fun x hx v => ?_⟩
  · rw [hdep] at hy
    rw [key y (Decomposition.depthLE_mono D hℓ b hy) v]; exact h.eq y hy v
  · rw [hcore] at hy
    obtain ⟨c, hc⟩ := h.mul y hy
    exact ⟨c, fun v => (key y hy v).trans (hc v)⟩
  · refine h.off _ (fun y hy h1 => hx y (by rwa [hcore]) ?_) _
    rw [hΘ, h1]; exact F.φ.φ_symm_apply x

end Along

namespace Perturbation

open Decomposition

/-! ## 2. The statement for one chart -/

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ}

/-- **The statement `HasPieceForms` for one chart `X` at `p`**, one isomorphism `Φ` of `p` with the centre and one choice of the data for the bundle of forms; the charts `X_b` at the pieces are arbitrary. -/
def HasPieceFormsAt {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (DX : X.FormData) (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ (Xb : p.floorPieces → ChartData δ) (DXb : ∀ b, (Xb b).FormData) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ κ : ℝ → ∀ b, X.Sp 0 → (Xb b).Sp 0, ∀ (ℓ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∃ (N : Set (X.Sp 0)) (A : ∀ b, X.Sp 0 → (Xb b).Fm 0 →L[ℝ] X.Fm 0), IsOpen N ∧ X.center ∈ N ∧
        (∀ b, IsScSmooth (E := X.Sp) (F := (Xb b).Sp) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (κ L b) ∧ ScFibMap (E := X.Sp) (F := (Xb b).Fm) (F' := X.Fm) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (A b)) ∧
        ∀ x ∈ N, ∀ hx : x ∈ X.O, ∃ (hq : ∀ b, κ L b x ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (κ L b x) (hq b))), (∀ b, κ L b x ∈ U b) ∧
          ∃ D : Decomposition stdRho L db β (X.glued x hx), D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (κ L b x) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ ∧
            ∀ (b) (ξ : (Xb b).Fm 0) (hξ : ξ ∈ (DXb b).model.fib ⟨κ L b x, hq b⟩), ∃ h : A b x ξ ∈ DX.model.fib ⟨x, hx⟩,
              D.IsPushForm b ℓ ((Ψ b).symm.actCLE ((DXb b).formOf ⟨κ L b x, hq b⟩ ξ hξ)) (DX.formOf ⟨x, hx⟩ (A b x ξ) h)

/-- `HasPieceForms` is the statement for all full charts at `p`. -/
theorem HasPieceForms.at (h : HasPieceForms p db) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) {X : ChartData δ} (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (DX : X.FormData) :
    HasPieceFormsAt Φ DX db := fun Xb DXb Φb hXb => h V hd hV X DX Xb DXb Φ Φb hX hXb

variable {X₁ : ChartData δ} {Φ₁ : Building.Iso p (X₁.glued X₁.center X₁.center_mem)} {DX₁ : X₁.FormData}

/-- **One chart at `p` is sufficient** for the transport of forms from the pieces to the buildings near `p`: a full chart `X₁`, for which the parts of the buildings have constant areas near the centre. -/
theorem hasPieceForms_of_chart (hX₁ : X₁.IsFull) (hA : X₁.AreaNear) (h : ∀ V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → HasPieceFormsAt Φ₁ DX₁ db) : HasPieceForms p db := by
  intro V hd hV X DX Xb DXb Φ Φb hX hXb
  let _ : ∀ c, Fintype (markedPieces X₁.B X₁.P c).marks := fun c => Fintype.ofFinite _
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  obtain ⟨C⟩ := FamChange.nonempty (A := X.toFam) X₁.center_mem (Φ.symm.trans Φ₁)
  obtain ⟨M, B, m1, m2, m3, m4⟩ := C.exists_inverseMaps hX hX₁ DX DX₁
  -- the map `f` on `{r ≥ 0}`
  have hf : IsScSmooth (E := X.Sp) (F := X₁.Sp) (C.O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}) C.f := C.tr.smooth
  have hquad : ∀ x ∈ C.O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}, C.f x ∈ {y : X₁.Sp 0 | ∀ m, 0 ≤ y.1.1 m} := fun x hx m => by
    rw [C.tr.r_eq x hx.1 hx.2]; exact C.T.newR_nonneg (C.tr.sub hx.1) hx.2 m
  have hrel : ∀ {Y : ChartData δ} {O : Set (Y.Sp 0)}, IsOpen O → IsRelOpenInQuadrant Y.Sp {x | ∀ m, 0 ≤ x.1.1 m} (O ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := fun {Y O} hO => ⟨Y.retr.relOpen.isPartialQuadrant, O, hO, rfl⟩
  filter_upwards [h V hd hV Xb DXb Φb hXb, exists_oneFloorTest isStraightening_stdRho Φ₁ Φb hXb, exists_nearCentre hA Φ₁ Φb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0] with σ ⟨κ, h1⟩ ⟨U₃, u3, u4, 𝒩₃, hfl⟩ ⟨ε₀, h2⟩ h3 hσ
  refine ⟨fun L b x => κ L b (C.f x), fun ℓ U hU 𝒩 => ?_⟩
  obtain ⟨𝒩₁, hmove⟩ := exists_movedTest_symm (db := db) Φ Φ₁ Φb C 𝒩
  obtain ⟨𝒩₂, hthin⟩ := exists_thin (ρ := stdRho) (Φ := Φ₁) (Φb := Φb) hσ
  have hexp : Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * L)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  filter_upwards [h1 ℓ (fun b => U b ∩ ({q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q} ∩ U₃ b)) (fun b => inter_mem (hU b) (inter_mem (h3 b) (u3 b))) (𝒩₁.union (𝒩₂.union 𝒩₃)), eventually_gt_atTop 0, eventually_ge_atTop ℓ,
    (hexp.comp (tendsto_atTop_add_const_right _ 4 tendsto_id)).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num), (hexp.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)] with L ⟨N, A, n1, n2, n3, n4⟩ hL hℓ l2 l3
  -- the neighbourhood of the centre of `X`
  obtain ⟨-, O, o1, o2⟩ := (hrel (Y := X) C.tr.isOpen).inter_preimage (continuousOn_of_isScSmooth hf) (n1.inter m1)
  have hc : X.center ∈ O := by
    have h4 : X.center ∈ O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m} := by
      rw [← o2]
      refine ⟨⟨C.tr.mem, r_nonneg X.center_mem⟩, ?_⟩
      change C.f X.center ∈ N ∩ M
      have h5 : C.f X.center = X₁.center := C.f_center
      rw [h5]; exact ⟨n2, m2⟩
    exact h4.1
  obtain ⟨W, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 ((m4.and hmove).and (eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (h2.and (hthin.and hfl)))))
  have hsub : ∀ x ∈ O ∩ W ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}, x ∈ C.O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m} ∧ C.f x ∈ N ∩ M := fun x hx => by
    have h4 : x ∈ O ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m} := ⟨hx.1.1, hx.2⟩
    rw [← o2] at h4; exact h4
  have q1 := hrel (Y := X) (o1.inter w2)
  have s1 : IsScSmooth (E := X.Sp) (F := X₁.Sp) (O ∩ W ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}) C.f := IsScSmooth.of_subset q1.isScDomain (fun x hx => (hsub x hx).1) hf
  have s2 : MapsTo C.f (O ∩ W ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}) (N ∩ {y | ∀ m, 0 ≤ y.1.1 m}) := fun x hx => ⟨(hsub x hx).2.1, hquad x (hsub x hx).1⟩
  have s3 : MapsTo C.f (O ∩ W ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}) (M ∩ {y | ∀ m, 0 ≤ y.1.1 m}) := fun x hx => ⟨(hsub x hx).2.2, hquad x (hsub x hx).1⟩
  refine ⟨O ∩ W, fun b x => (B (C.f x)).comp (A b (C.f x)), o1.inter w2, ⟨hc, w3⟩, fun b => ⟨IsScSmooth.comp q1.isScDomain (hrel (Y := X₁) n1).isScDomain (n3 b).1 s1 s2, ?_⟩, fun x hx hxO => ?_⟩
  · have a1 : ScFibMap (E := X.Sp) (F := (Xb b).Fm) (F' := X₁.Fm) (O ∩ W ∩ {x : X.Sp 0 | ∀ m, 0 ≤ x.1.1 m}) fun x => (A b (C.f x)).comp (ContinuousLinearMap.id ℝ ((Xb b).Fm 0)) :=
      ScFibMap.comp q1 (hrel (Y := X₁) n1) s1 s2 (n3 b).2 (ScFibMap.const q1 (ScOperator.id _))
    exact ScFibMap.comp q1 (hrel (Y := X₁) m1) s1 s3 m3 a1
  -- the decomposition over a point of the neighbourhood
  obtain ⟨⟨k1, k2⟩, k3⟩ := w1 hx.2
  obtain ⟨hx', hy, F, hF, hR⟩ := k1 hxO
  obtain ⟨k4, k5, k6⟩ := k3 hx'
  obtain ⟨hq, β, Ψ, a1, D, a2, a3, a4⟩ := n4 (C.f x) (hsub x ⟨hx, r_nonneg hxO⟩).2.1 hy
  have hr : D.HasRatio Ψ σ := fun e _ hw => Decomposition.exists_ratio_end a2 (fun b => (a1 b).2.1) e hw
  have nd : IsNearDec Φ₁ Φb σ ε₀ D (Building.Iso.refl _) Ψ (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (κ L b (C.f x)) (hq b))) := ⟨k4 hy, hσ, hL, l2, l3, hr, a2, k5 hy L _ _ _ hq β Ψ db D a3.right.left⟩
  have hpl : ∀ b, (β b).IsPlain := fun b => u4 b _ (a1 b).2.2 (hq b) (Ψ b)
  have hS : ∀ z ∈ D.shallow (L + 4), D.Θ z ∉ (X₁.glued (C.f x) hy).data.punct := by
    rintro ⟨b, z⟩ hz
    exact nd.punct isStraightening_stdRho hz fun hp => self_notMem_shallow (D := D) (e := ⟨b, z⟩) (BuildingData.mem_free_of hp fun z' h => h.elim ((hpl b).not_iface _ _) ((hpl b).not_iface _ _)) _ hz
  -- the isomorphism may shift the floors separately
  let F' : Building.Iso (X₁.glued (C.f x) hy) (X.glued x hxO) := F.symm
  have hag := F'.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt (X₁.glued (C.f x) hy).data.punct
  choose m hm using k6 hy L hL _ _ _ hq β Ψ db D _ (fun b => (a1 b).2.2) hr a2 a3.right.right
  obtain ⟨c, hc'⟩ := hag.comm_a
  have hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → (X.glued x hxO).data.a (F'.φ.φ (D.Θ ⟨b, y⟩)) = (X₁.glued (C.f x) hy).data.a (D.Θ ⟨b, y⟩) + c (m b) := fun b y hy => by
    rw [hc' _ (hS _ hy) (hS _ hy), hm b y hy]
  have hT : ∀ t, (X.glued x hxO).data.IsTrivialCyl (F'.φ.φ t) ↔ (X₁.glued (C.f x) hy).data.IsTrivialCyl t := fun t => Building.isTrivialCyl_iso F' t
  refine ⟨hq, β, Ψ, fun b => (a1 b).1, D.along hL isStraightening_stdRho hag hT Subset.rfl hS _ hs, along_isExact a2 hL isStraightening_stdRho hag hT Subset.rfl hS _ hs, ?_, fun b ξ hξ => ?_⟩
  · exact k2 hxO hx' hy F hF D (Building.Iso.refl _) Ψ a3.left
  · obtain ⟨h5, h6⟩ := a4 b ξ hξ
    obtain ⟨h7, h8⟩ := hR.formOf h5
    refine ⟨h7, ?_⟩
    have h9 := h6.along (D' := D.along hL isStraightening_stdRho hag hT Subset.rfl hS _ hs) a2 hL hℓ F' rfl fun _ => rfl
    rw [← h8] at h9
    exact h9

/-! ## 3. A chart with the data of the pieces and of the bundle -/

/-- **Every building is the centre of a full chart with the data of the pieces and the data of the bundle of forms.** -/
theorem exists_fullChart_pieceInput_crData (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty X.CRData ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ ∀ [(bld X.hB).Partition], ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, 𝔛.IsPieces := by
  have area : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), _ := fun {I} _ {Y B} hB => exists_integral_model (H := H) (I := I) (Y := Y) (B := B) hB
  obtain ⟨X, -, ⟨f⟩, -, h3, h4⟩ := Building.exists_nat_chartData_discs δ (fun hB z => pieceNhd hB z ∩ (area hB).choose z) (fun hB z => inter_mem (pieceNhd_mem hB z) ((area hB).choose_spec.1 z)) α Neck.isCutoff_stdCutoff
  have hA : X.AreaNear := by
    refine ((area X.hB).choose_spec.2 X.𝓕 (fun z hz => (h4 z hz).trans inter_subset_right) X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
    exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1
  obtain ⟨W, hW, h1⟩ := (holdsForSmall_crData (δ := δ)) X
  obtain ⟨U, a1, a2, a3, a4, h2, -, h5⟩ := X.exists_isFull hW
  exact ⟨X.withU U a1 a2 a3 a4, h5, h1 U a1 a2 a3 a4 h2, ⟨f⟩, fun {_} => exists_pieceInput (X.withU U a1 a2 a3 a4) h3 (fun z hz => (h4 z hz).trans inter_subset_left) (hA.withU a1 a2 a3 a4)⟩

/-- **A full chart at `p` with families at the pieces of `p` and with the data of the bundle of forms**; the relation `famRel` is the inclusion of the pieces. -/
theorem exists_onePieceFormInput (p : Building H 3 (δ.δ 0).δ) [p.Partition] :
    ∃ (X : ChartData δ) (_ : X.CRData) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)),
      X.IsFull ∧ ∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y := by
  obtain ⟨X, hX, ⟨DX⟩, ⟨f⟩, h⟩ := exists_fullChart_pieceInput_crData p
  obtain ⟨Φ, 𝔛, ΦA, h1⟩ := exists_rel_of_parts f h
  exact ⟨X, DX, Φ, 𝔛, ΦA, hX, h1⟩

/-- **`HasPieceForms` for all buildings**, from `HasPieceFormsAt` for the charts with families at the pieces. -/
theorem hasPieceForms_of_pieceInput (h : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
      ∀ (X : ChartData δ) (DX : X.CRData) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)), X.IsFull →
        (∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y) → HasPieceFormsAt Φ DX.toFormData db)
    (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : HasPieceForms p db := by
  obtain ⟨X, DX, Φ, 𝔛, ΦA, hX, h1⟩ := exists_onePieceFormInput p
  exact hasPieceForms_of_chart hX 𝔛.area fun V hd hV => h p db V hd hV X DX Φ 𝔛 ΦA hX h1

/-- **`HasPieceForms` for all buildings** from the statement for one full chart at each building. -/
theorem hasPieceForms_of_oneChart (h : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) →
      ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (DX : X.FormData), X.IsFull ∧ X.AreaNear ∧ HasPieceFormsAt Φ DX db)
    (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : HasPieceForms p db := fun V hd hV => by
  obtain ⟨X, Φ, DX, hX, hA, h1⟩ := h p db V hd hV
  exact hasPieceForms_of_chart hX hA (fun _ _ _ => h1) V hd hV

end Perturbation

end SFT
