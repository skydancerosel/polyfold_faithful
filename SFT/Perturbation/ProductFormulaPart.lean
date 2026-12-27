import SFT.Perturbation.VisibleRigidValues
import SFT.Perturbation.DecompositionUnionValue
import SFT.Perturbation.CollarExistsSame
import SFT.Perturbation.InductionPartGood
import SFT.Perturbation.InductionPropagates
import SFT.Perturbation.SameShapeRatio
import SFT.Perturbation.StraightMembers

/-!
# The product formula, 1: one piece near one part

Blueprint for the consistent perturbations, D1.11. Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `y` be a part of `p`, `Ψ(r)` a member of a chart at `y`, and `γ` a connected building with one floor which agrees with `Ψ(r)` up to a large depth, by an isomorphism `e` of the domains.

* `isCollarAt_part`: the collar formula at a connected part whose pieces are solutions, for one floor and for several floors.
* `isCoreForm_along`: if two decompositions correspond under `e`, then the forms on the cores are the same for forms which correspond under `e`.
* **`isCollarValue_along`**: if `Λ` has the same values along `e`, and the collar formula of the decomposition of `α` has the values of `Λ`, then this holds for the decomposition of `γ` too, at every form on `γ`.
* `nearExact_of_nearDecompositionId`: decompositions of the members of a chart themselves, from decompositions of isomorphic buildings; the collar formula at a part contains the existence of the latter.
* **`eventually_partValue`**: `γ` has an exact decomposition near the identity of `y` whose collar formula has the value `Λ(γ, θ)` at every form `θ` on `γ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData Building Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q]

/-! ## 1. Decompositions which correspond to each other -/

section Along

variable {K : Type} [Finite K] {ρ : EndStraightening H} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α γ : Building H 3 (δ.δ 0).δ} {D : Decomposition ρ L d β α} {D' : Decomposition ρ L d β γ} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)}

/-- **The forms on the cores are the same** for forms which correspond to each other, if `Θ' = e ∘ Θ`. -/
theorem isCoreForm_along (hD : D.IsExact N) (hL : 0 < L) {e : α.dom.Iso γ.dom} (hΘ : ∀ y, D'.Θ y = e.φ (D.Θ y)) (hc : ∀ b, D'.core b = D.core b) {η : α.Forms} {θ : γ.Forms} (h : Corr e η θ) {eb : ∀ b, (β b).Forms} : D'.IsCoreForm θ eb ↔ D.IsCoreForm η eb := by
  have key : ∀ b, ∀ y ∈ D.core b, ∀ w, θ.eval (D'.Θ ⟨b, y⟩) (tm (β b).dom γ.dom (fun y => D'.Θ ⟨b, y⟩) y w) = η.eval (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y w) := fun b y hy w => by
    have h1 := hD.isLocalHolIso hL (core_shallow (by linarith) hy)
    have h2 : (fun y => D'.Θ ⟨b, y⟩) = fun y => e.φ (D.Θ ⟨b, y⟩) := funext fun y => hΘ _
    have h3 : tm (β b).dom γ.dom (fun y => D'.Θ ⟨b, y⟩) y w = tm α.dom γ.dom e.φ (D.Θ ⟨b, y⟩) (tm (β b).dom α.dom (fun y => D.Θ ⟨b, y⟩) y w) := by
      rw [h2]; exact tm_comp (e.φ.contMDiff.mdifferentiableAt (by simp)) h1.mdifferentiableAt w
    rw [h3, hΘ]; exact h _ _
  constructor
  · intro h'
    refine ⟨fun b y hy v => ?_, fun b y hy v => h'.zero b y (by rwa [hc]) v, fun x hx v => ?_⟩
    · rw [h'.core b y (by rwa [hc]) v, key b y hy]
    · rw [← h x v]
      exact h'.off _ (fun b y hy h1 => hx b y (by rwa [← hc]) (e.φ.injective ((hΘ _).symm.trans h1))) _
  · intro h'
    refine ⟨fun b y hy v => ?_, fun b y hy v => h'.zero b y (by rwa [← hc]) v, fun x hx v => ?_⟩
    · rw [hc] at hy
      rw [h'.core b y hy v, key b y hy]
    · rw [← h.symm x v]
      exact h'.off _ (fun b y hy h1 => hx b y (by rwa [hc]) ((hΘ _).trans (by rw [h1]; exact e.φ_symm_apply x))) _

/-- **A form with forms on the cores corresponds to a form on `α`**, if the maps agree at the points `Θ(y)`, `y` of depth `< L + 4`. -/
theorem exists_corr_of_isCoreForm (hD : D.IsExact N) (hL : 0 < L) {e : α.dom.Iso γ.dom} (hΘ : ∀ y, D'.Θ y = e.φ (D.Θ y)) (hc : ∀ b, D'.core b = D.core b) {S : Set α.dom.S} (h : BuildingData.AgreesAlong e α.data γ.data S) (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S)
    {θ : γ.Forms} {eb : ∀ b, (β b).Forms} (hb : D'.IsCoreForm θ eb) : ∃ η : α.Forms, Corr e η θ := by
  have hcl : IsClosed (⋃ b, (fun y => D'.Θ ⟨b, y⟩) '' D.core b) := isClosed_iUnion_of_finite fun b => by
    refine ((isClosed_core b).isCompact.image_of_continuousOn fun y hy => ?_).isClosed
    have h1 := (hD.isLocalHolIso hL (core_shallow (by linarith) hy)).mdifferentiableAt.continuousAt
    have h2 : (fun y => D'.Θ ⟨b, y⟩) = fun y => e.φ (D.Θ ⟨b, y⟩) := funext fun y => hΘ _
    rw [h2]
    exact (e.φ.continuous.continuousAt.comp h1).continuousWithinAt
  have key : ∀ ζ, (∀ᶠ z in 𝓝 ζ, ∀ v, θ.eval z v = 0) ∨ ∀ᶠ z in 𝓝 ζ, z ∉ e.φ.symm ⁻¹' S := fun ζ => by
    by_cases hx : ζ ∈ ⋃ b, (fun y => D'.Θ ⟨b, y⟩) '' D.core b
    · right
      obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.1 hx
      have hy' : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) := core_shallow (by linarith) hy
      obtain ⟨o, o1, o2, -⟩ := (hD.isLocalHolIso hL hy').exists_local_homeo
      have h1 : ∀ᶠ x in 𝓝 (o y), x ∉ S := by
        filter_upwards [(o.tendsto_symm o1).eventually (((isOpen_shallow (D := D) (M := L + 4) (by linarith)).preimage continuous_sigmaMk).mem_nhds hy'), o.eventually_right_inverse' o1] with x x1 x2
        rw [← x2, o2]; exact hS _ x1
      have h2 : e.φ.symm (D'.Θ ⟨b, y⟩) = o y := by
        rw [o2, hΘ]; exact e.φ.symm_apply_apply _
      have h3 : Tendsto e.φ.symm (𝓝 (D'.Θ ⟨b, y⟩)) (𝓝 (o y)) := h2 ▸ e.φ.symm.continuous.tendsto _
      exact h3.eventually h1
    · left
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz v
      exact hb.off z (fun b y hy h1 => hz (mem_iUnion.2 ⟨b, y, by rwa [← hc], h1⟩)) v
  obtain ⟨η, hη⟩ := exists_corr_of_agrees h.symm θ key
  exact ⟨η, hη.symm⟩

/-- **The values of the collar formula along `e`.** -/
theorem isCollarValue_along [Fintype K] (hD : D.IsExact N) (hL : 0 < L) {e : α.dom.Iso γ.dom} (hΘ : ∀ y, D'.Θ y = e.φ (D.Θ y)) (hc : ∀ b, D'.core b = D.core b) {S : Set α.dom.S} (h : BuildingData.AgreesAlong e α.data γ.data S) (hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ S)
    {Λ : FormSpace δ → ℚ≥0} (hs : SameAlong Λ e) {Λb : K → FormSpace δ → ℚ≥0} (hv : ∀ η, D.IsCollarValue Λb η (Λ (formClass α η))) (θ : γ.Forms) : D'.IsCollarValue Λb θ (Λ (formClass γ θ)) := by
  constructor
  · intro eb hb
    obtain ⟨η, hη⟩ := exists_corr_of_isCoreForm hD hL hΘ hc h hS hb
    rw [← hs.same η θ hη]
    exact (hv η).1 eb ((isCoreForm_along hD hL hΘ hc hη).1 hb)
  · intro hn
    by_contra h0
    obtain ⟨η, hη⟩ := hs.right θ (pos_iff_ne_zero.2 h0)
    exact h0 ((hs.same η θ hη).symm.trans ((hv η).2 fun ⟨eb, hb⟩ => hn ⟨eb, (isCoreForm_along hD hL hΘ hc hη).2 hb⟩))

end Along

variable [CompactSpace Q]

/-! ## 2. The collar formula at a part -/

/-- **The collar formula near a connected part** whose pieces are solutions: for one floor it is a property of `Λ`, for several floors it is part of the induction hypothesis. -/
theorem isCollarAt_part {R : CRRep δ} {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K} {y : Building H 3 (δ.δ 0).δ} {t : ℝ} (hy : IsGood R stdRho 𝒟 a) (hc : DataKeys.free (δ := δ) a) (ha : DataKeys.Mem a y) (hcyl : y.CylHolomorphic)
    (hp : letI := DataKeys.part a y; ∀ b : y.floorPieces, (buildingClass δ (y.piece b), t) ∈ (𝒟 (DataKeys.key a y b)).sols) :
    letI := DataKeys.part a y; IsCollarAt stdRho y (fun b => (𝒟 (DataKeys.key a y b)).d) (fun b => (𝒟 (DataKeys.key a y b)).Λ) (𝒟 a).Λ := by
  letI := DataKeys.part a y
  by_cases ht : y.data.top = 0
  · obtain ⟨W, hW, hW'⟩ := hy.disc hc
    have e1 : ∀ b, DataKeys.key a y b = a := fun b => (DataKeys.piece_iso a y ha hc ht b).1
    have hw : y.IsWhole := fun b => (DataKeys.piece_iso a y ha hc ht b).2
    have hpl : y.IsPlain := ⟨ht, DataKeys.not_isTrivialCyl a y ha hc ht⟩
    let b₀ : y.floorPieces := Classical.arbitrary _
    obtain ⟨f, -⟩ := hw b₀
    have h1 : (buildingClass δ y, t) ∈ (𝒟 a).sols := by
      have h := hp b₀
      rwa [e1 b₀, buildingClass_eq.2 ⟨f⟩] at h
    have e2 : (fun b : y.floorPieces => (𝒟 (DataKeys.key a y b)).d) = fun _ => (𝒟 a).d := funext fun b => by rw [e1 b]
    have e3 : (fun b : y.floorPieces => (𝒟 (DataKeys.key a y b)).Λ) = fun _ => (𝒟 a).Λ := funext fun b => by rw [e1 b]
    rw [e2, e3]
    exact isCollarAt_oneFloor (hy.blind hc) hpl hw h1.1 hW (hW' _ ⟨_, h1, rfl⟩) fun X _ => hasStraightMembers X _
  · exact hy.collar y t (mem_prodSols.2 ⟨ha, fun _ => Nat.one_le_iff_ne_zero.2 ht, hcyl, hp⟩)

/-! ## 3. Decompositions of the members of a chart -/

/-- **Decompositions of the members themselves.** If a building isomorphic to `Ψ(x)` has an exact decomposition near the identity, for all `x` near the centre, then so has `Ψ(x)`. -/
theorem nearExact_of_nearDecompositionId {y : Building H 3 (δ.δ 0).δ} [y.Partition] {X : ChartData δ} {Xb : y.floorPieces → ChartData δ} {db : y.floorPieces → DiscFam δ} {V : y.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {G : ∀ {L : ℝ} {β : y.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}, Decomposition stdRho L db β α → Prop}
    (hA : X.AreaNear) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) (Φ : Building.Iso y (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (y.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, y.piece b ∈ V b)
    (h : NearDecompositionId stdRho y db G) : NearExact Φ Φb db := by
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  filter_upwards [h X Xb Φ Φb hX hXb, exists_oneFloorTest isStraightening_stdRho Φ Φb hXb, exists_nearCentre hA Φ Φb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0] with σ h ⟨U₃, u3, u4, 𝒩₃, hfl⟩ ⟨ε₀, h2⟩ h3 hσ U hU 𝒩
  obtain ⟨𝒩₁, hthin⟩ := exists_thin (ρ := stdRho) (Φ := Φ) (Φb := Φb) hσ
  have hexp : Tendsto (fun L : ℝ => Real.exp (-2 * Real.pi * L)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  filter_upwards [h (fun b => U b ∩ ({q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q} ∩ U₃ b)) (fun b => inter_mem (hU b) (inter_mem (h3 b) (u3 b))) (𝒩.union (𝒩₁.union 𝒩₃)), eventually_gt_atTop 0,
    (hexp.comp (tendsto_atTop_add_const_right _ 4 tendsto_id)).eventually_lt_const (show (0 : ℝ) < 1 / 25000 by norm_num), (hexp.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).eventually_lt_const (show (0 : ℝ) < 1 / 2000 by norm_num)] with L h hL l2 l3
  filter_upwards [h, h2, hthin, hfl] with x h k1 k2 k3 hx
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, a1, D, a2, a3, -⟩ := h hx
  have hr : D.HasRatio Ψ σ := fun e _ hw => Decomposition.exists_ratio_end a2 (fun b => (a1 b).2.1) e hw
  have n : IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) := ⟨k1 hx, hσ, hL, l2, l3, hr, a2, k2 hx L α Ψ₀ q hq β Ψ db D a3.right.left⟩
  have hpl : ∀ b, (β b).IsPlain := fun b => u4 b _ (a1 b).2.2 (hq b) (Ψ b)
  have hS : ∀ z ∈ D.shallow (L + 4), D.Θ z ∉ α.data.punct := by
    rintro ⟨b, z⟩ hz
    exact n.punct isStraightening_stdRho hz fun hp => self_notMem_shallow (D := D) (e := ⟨b, z⟩) (BuildingData.mem_free_of hp fun z' h => h.elim ((hpl b).not_iface _ _) ((hpl b).not_iface _ _)) _ hz
  obtain ⟨D', b1, b2, -⟩ := exists_along a2 hL isStraightening_stdRho (k3 hx L hL α Ψ₀ q hq β Ψ db D _ (fun b => (a1 b).2.2) hr a2 a3.right.right) (Ψ₀.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt α.data.punct) (fun t => Building.isTrivialCyl_iso Ψ₀ t) Subset.rfl hS
  refine ⟨q, hq, β, Ψ, fun b => (a1 b).1, D', b1, fun b i z hz => ?_⟩
  obtain ⟨s, s1, s2⟩ := a3.left b i z hz
  exact ⟨s, s1, (b2 _).trans s2⟩

/-! ## 4. Decompositions of a building which agrees with a member of the chart at the part -/

/-- **An exact decomposition of `γ` with the values of `Λ`.** For large `σ`, all neighbourhoods `U_b`, all tests `𝒩` and all large `L` there is a depth `ℓ` such that, for `r` near the centre: if `γ` and `Ψ(r)` have one floor and no trivial cylinders, and `γ` agrees with `Ψ(r)` up to the depth `ℓ` by `e`, and if `Λ` has the same values along `e`,
then `γ` has an exact decomposition into members of the charts `X_b` with parameters in `U_b`, near the identity by `e`, for which the collar formula has the value `Λ(γ, θ)` at every form `θ`. -/
theorem eventually_partValue {y : Building H 3 (δ.δ 0).δ} [y.Partition] {X : ChartData δ} {Xb : y.floorPieces → ChartData δ} {db : y.floorPieces → DiscFam δ} {V : y.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {Λb : y.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} (hA : X.AreaNear) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull)
    (Φ : Building.Iso y (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (y.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, y.piece b ∈ V b) (hS : ∀ b, HasStraightCollar (Xb b) (db b) (Λb b))
    (hU : UniqueNearId y db) (hΛ : IsCollarAt stdRho y db Λb Λ) :
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ ℓ : ℝ, ∀ᶠ r in 𝓝 X.center, ∀ hr : r ∈ X.O,
      ∀ (γ : Building H 3 (δ.δ 0).δ) (e : (X.glued r hr).dom.Iso γ.dom), γ.IsPlain → (X.glued r hr).IsPlain → BuildingData.AgreesAlong e (X.glued r hr).data γ.data (ChartData.hidden r ℓ) → SameAlong Λ e →
        ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O), (∀ b, q b ∈ U b) ∧ ∃ D : Decomposition stdRho L db (fun b => (Xb b).glued (q b) (hq b)) γ, D.IsExact (fun b => normDiscs (Xb b) (db b) σ (q b) (hq b)) ∧
          (∀ b i, ∀ z ∈ 𝒩.C b i, (⟨b, (Xb b).pr (q b) z⟩ : Σ b, ((Xb b).glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) ∧ ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (Xb b).pr (q b) z⟩ = e.φ (X.pr r s)) ∧
          ∀ θ : γ.Forms, D.IsCollarValue Λb θ (Λ (formClass γ θ)) := by
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  filter_upwards [exists_visible hA hXb Φ Φb hd hV hS (nearExact_of_nearDecompositionId hA hX hXb Φ Φb hd hV hΛ), eventually_valueAt Φ Φb hd hV hU hΛ hX hXb, eventually_all.2 fun b => eventually_isRatio (Xb b) (hd b) (hV' b), eventually_ge_atTop 0, exists_oneFloorTest isStraightening_stdRho Φ Φb hXb] with σ h1 ⟨U₁, u1, 𝒩₁, h2⟩ h3 hσ ⟨U₃, u3, _, 𝒩₃, hfl⟩ U hUn 𝒩
  choose M hM using fun b i => exists_core_shallow_of_ratio (d := db b) (X := Xb b) (C := 𝒩.C b i) ⟨𝒩.compact b i, 𝒩.off b i⟩
  let U₂ : ∀ b, Set ((Xb b).Sp 0) := fun b => {q | ∀ i, ∀ (hq : q ∈ (Xb b).O) {K : Type} {ρ : EndStraightening H} {L : ℝ} {db' : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition ρ L db' β α) (N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)),
      D.IsExact N → ∀ (k : K) (Ψ : Building.Iso (β k) ((Xb b).glued q hq)), (∀ x, N k x ⊆ pullDiscs Ψ (normDiscs (Xb b) (db b) σ q hq) x) → ∀ y ∈ 𝒩.C b i, (⟨k, Ψ.φ.symm.φ ((Xb b).pr q y)⟩ : Σ b, (β b).dom.S) ∈ D.shallow (M b i)}
  have u2 : ∀ b, U₂ b ∈ 𝓝 (Xb b).center := fun b => eventually_all.2 fun i => hM b i σ hσ (h3 b)
  filter_upwards [h1 (fun b => (U b ∩ U₁ b) ∩ (U₂ b ∩ ({q | ∀ z (hz : z ∈ (Xb b).B.neg ∪ (Xb b).B.pos), IsRatio (Xb b) (db b) σ hz q} ∩ U₃ b))) (fun b => inter_mem (inter_mem (hUn b) (u1 b)) (inter_mem (u2 b) (inter_mem (h3 b) (u3 b)))) (𝒩.union (𝒩₁.union 𝒩₃)), h2, eventually_gt_atTop 0, eventually_all.2 fun b => eventually_all.2 fun i => eventually_ge_atTop (M b i)] with L ⟨ℓ, h4⟩ h5 hL h6
  refine ⟨ℓ, ?_⟩
  filter_upwards [h4, h5, hfl] with r r1 r2 r3 hr γ e hγ hrp hag hsame
  obtain ⟨q, hq, a1, D, a2, a3, a4⟩ := r1 hr
  have hN : ∀ b, ∀ x : ((Xb b).glued (q b) (hq b)).dom.S, normDiscs (Xb b) (db b) σ (q b) (hq b) x ⊆ pullDiscs (Building.Iso.refl ((Xb b).glued (q b) (hq b))) (normDiscs (Xb b) (db b) σ (q b) (hq b)) x := fun b x h hh => ⟨h, hh, Eventually.of_forall fun _ => rfl⟩
  have hpull : D.IsExact fun b => pullDiscs (Building.Iso.refl ((Xb b).glued (q b) (hq b))) (normDiscs (Xb b) (db b) σ (q b) (hq b)) := a2.mono fun b x _ => hN b x
  have hrat : D.HasRatio (fun b => Building.Iso.refl ((Xb b).glued (q b) (hq b))) σ := fun e _ hw => Decomposition.exists_ratio_end hpull (fun b => (a1 b).2.2.1) e hw
  have hone : D.OneFloor := r3 hr L hL _ (Building.Iso.refl _) q hq _ (fun _ => Building.Iso.refl _) db D _ (fun b => (a1 b).2.2.2) hrat hpull a3.right.right
  obtain ⟨D', b1, b2, b3⟩ := exists_along a2 hL isStraightening_stdRho hone hag (fun x => iff_of_false (hγ.not_cyl _) (hrp.not_cyl x)) (punct_subset_hidden hr ℓ) a4
  refine ⟨q, hq, fun b => (a1 b).1.1, D', b1, fun b i z hz => ⟨?_, ?_⟩, fun θ => ?_⟩
  · exact shallow_mono (by linarith [h6 b i]) ((a1 b).2.1 i (hq b) D' _ b1 b (Building.Iso.refl _) (hN b) z hz)
  · obtain ⟨s, s1, s2⟩ := a3.left b i z hz
    have s2 : D.Θ ⟨b, (Xb b).pr (q b) z⟩ = X.pr r s := s2
    exact ⟨s, s1, by rw [b2, s2]⟩
  · exact isCollarValue_along a2 hL b2 b3 hag a4 hsame (fun η => r2 hr _ (Building.Iso.refl _) q hq _ (fun _ => Building.Iso.refl _) D (fun b => (a1 b).1.2) (a2.mono fun b x _ => hN b x) a3.right.left η) θ

end SFT
