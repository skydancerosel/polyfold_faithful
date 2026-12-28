import SFT.MarkedInvariance.UnionGermSheets
import SFT.MarkedInvariance.UnionGermFrames
import SFT.MarkedInvariance.UnionGermLinear
import SFT.MarkedInvariance.ShiftSheets

/-!
# The exchange of the first coordinate for sheets which are invariant under translations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.5.

Let `S` be an oriented sheet in `ℝᵏ × G`, which is near `(t₀, g₀)` invariant under small translations in `ℝᵏ`, with its oriented tangent spaces.

* `Sheet.exists_shift_frame`: the tangent spaces near `(t₀, g₀)` have frames `(e₁, 0), …, (e_k, 0), (0, w₁), …, (0, w_p)`.
* **`Sheet.exists_integ_shift`**: `∫_{S ∩ (V × K)} ϑ ∧ β · ∫_{V'} ϑ = ∫_{S ∩ (V' × K)} ϑ ∧ β · ∫_V ϑ` for small Borel sets `V`, `V'` near `t₀` and `K` near `g₀`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold

namespace SFT

noncomputable section

namespace Sheet

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {k m p : ℕ}

/-- Independent parameter vectors give a frame of the tangent space, with a sign. -/
theorem exists_isFrame (S : Sheet E m) {u : Par m} (hu : u ∈ S.dom) {c : Fin m → Par m} (hc : LinearIndependent ℝ c) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ S.IsFrame (S.φ u) (fun i => S.dφ u (c i)) s := by
  let L : Par m →ₗ[ℝ] Par m := (parBasis m).constr ℝ c
  have hL : ∀ i, L (parBasis m i) = c i := fun i => (parBasis m).constr_basis ℝ c i
  have hk : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have h1 : ∑ i, (parBasis m).repr x i • c i = 0 := by
      rw [← hx]; exact ((parBasis m).constr_apply_fintype ℝ c x).symm
    have h2 := Fintype.linearIndependent_iff.1 hc _ h1
    exact (parBasis m).repr.map_eq_zero_iff.1 (Finsupp.ext h2)
  have hd : LinearMap.det L ≠ 0 := (LinearMap.isUnit_det L ((LinearMap.isUnit_iff_ker_eq_bot L).2 hk)).ne_zero
  have hd' : (LinearMap.toContinuousLinearMap L).det = LinearMap.det L := rfl
  have hs := S.sgn_eq u hu
  have key : ∀ s : ℝ, 0 < s * S.sgn u * LinearMap.det L → S.IsFrame (S.φ u) (fun i => S.dφ u (c i)) s := fun s h => ⟨rfl, u, hu, rfl, LinearMap.toContinuousLinearMap L, hd' ▸ h, fun i => by
    change S.dφ u (c i) = S.dφ u (L (parBasis m i)); rw [hL]⟩
  have hn : S.sgn u * LinearMap.det L ≠ 0 := mul_ne_zero (by rcases hs with h | h <;> rw [h] <;> norm_num) hd
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨-1, Or.inr rfl, key _ (by linarith)⟩
  · exact ⟨1, Or.inl rfl, key _ (by linarith)⟩

/-- The translations are tangent to a sheet which is invariant under small translations in the first factor. -/
theorem exists_shift_preimage [MeasurableSpace (Par k × G)] [BorelSpace (Par k × G)] (S : Sheet (Par k × G) m) {W₁ : Set (Par k)} {W₂ : Set G} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hsh : ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ g ∈ W₂, (t, g) ∈ S.carrier → (t', g) ∈ S.carrier)
    {u : Par m} (hz : S.φ u ∈ W₁ ×ˢ W₂) (hu : u ∈ S.dom) (hd : S.dom ∈ 𝓝 u) (hc : ContinuousAt S.dφ u) (t : Par k) : ∃ x, S.dφ u x = (t, 0) := by
  have hφ : ContinuousAt S.φ u := (S.hasFDerivWithinAt u hu).continuousWithinAt.continuousAt hd
  refine S.mem_range_of_shift (fun _ : Unit => S) hd hc ?_
  have h1 : ContinuousAt (fun z : Par m × ℝ => S.φ z.1 + z.2 • ((t, 0) : Par k × G)) (u, 0) :=
    (ContinuousAt.comp (g := S.φ) (f := Prod.fst) (x := (u, (0 : ℝ))) hφ continuousAt_fst).add (continuousAt_snd.smul continuousAt_const)
  have h2 := h1.eventually_mem ((hW₁.prod hW₂).mem_nhds (by simpa using hz))
  have h3 := (show Tendsto Prod.fst (𝓝 (u, (0 : ℝ))) (𝓝 u) from continuousAt_fst).eventually (Filter.Eventually.and (hφ.eventually_mem ((hW₁.prod hW₂).mem_nhds hz)) hd)
  filter_upwards [h2, h3] with y h4 h5
  refine mem_iUnion.2 ⟨(), ?_⟩
  have h6 : S.φ y.1 + y.2 • ((t, 0) : Par k × G) = ((S.φ y.1).1 + y.2 • t, (S.φ y.1).2) := Prod.ext rfl (by simp)
  rw [h6] at h4 ⊢
  exact hsh _ h5.1.1 _ h4.1 _ h5.1.2 (mem_image_of_mem _ h5.2)

/-- **The frames near a point** of a sheet which is invariant under small translations in the first factor. -/
theorem exists_shift_frame [MeasurableSpace (Par k × G)] [BorelSpace (Par k × G)] (S : Sheet (Par k × G) (k + p)) {W₁ : Set (Par k)} {W₂ : Set G} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hsh : ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ g ∈ W₂, (t, g) ∈ S.carrier → (t', g) ∈ S.carrier)
    (hinj : ∀ u ∈ S.dom, Function.Injective (S.dφ u)) {z : Par k × G} (hz : z ∈ W₁ ×ˢ W₂) (hr : S.RegularAt z) : ∃ (w : Fin p → G) (s : ℝ), (s = 1 ∨ s = -1) ∧ S.IsFrame z (partFrame w) s := by
  obtain ⟨u, hu, rfl, hd, hc⟩ := hr
  have hE := S.exists_shift_preimage hW₁ hW₂ hsh hz hu hd hc
  obtain ⟨a, b, ha, hb, hl⟩ := exists_value_frame (S.dφ u : Par (k + p) →ₗ[ℝ] Par k × G) (hinj u hu) (parBasis k) hE (finrank_euclideanSpace_fin)
  obtain ⟨s, hs, h7⟩ := S.exists_isFrame hu hl
  refine ⟨fun j => (S.dφ u (b j)).2, s, hs, ?_⟩
  convert h7 using 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [partFrame, Fin.append_left]; exact (ha i).symm
  · simp only [partFrame, Fin.append_right]; exact Prod.ext (hb j).symm rfl

/-- The map `((t, g), t') ↦ (t, (t', g))`. -/
def shiftE (k : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : ((Par k × G) × Par k) ≃L[ℝ] Par k × (Par k × G) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Par k) G (Par k)).trans ((ContinuousLinearEquiv.refl ℝ (Par k)).prodCongr (ContinuousLinearEquiv.prodComm ℝ G (Par k)))

theorem shiftE_apply (t : Par k) (g : G) (t' : Par k) : shiftE k G ((t, g), t') = (t, (t', g)) := rfl

/-- The positive frames of `S × ℝᵏ` and `ℝᵏ × S` agree up to the sign `(-1)^{pk}`. -/
theorem posFrames_shift {S : Sheet (Par k × G) (k + p)} {t t' : Par k} {g : G} {w : Fin p → G} {s : ℝ} (h : S.IsFrame (t, g) (partFrame w) s) (h' : S.IsFrame (t', g) (partFrame w) s) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (he : ε = (-1 : ℝ) ^ (p * k)) :
    (((S.prod (full k)).map (shiftE k G)).cast (Nat.add_comm (k + p) k)).posFrames (t, (t', g)) = (((full k).prod S).signed hε).posFrames (t, (t', g)) := by
  have h1 := ((h.prod (isFrame_full t')).map (shiftE k G)).cast (Nat.add_comm (k + p) k)
  rw [mul_one] at h1
  let A : Fin k → Par k × (Par k × G) := fun i => (parBasis k i, 0)
  let B : Fin p → Par k × (Par k × G) := fun j => (0, (0, w j))
  let C : Fin k → Par k × (Par k × G) := fun j => (0, (parBasis k j, 0))
  have h2 := h1.reindex (l' := k + (p + k)) (by omega)
  have h3 : (fun i => (fun i => shiftE k G (appendFrame (partFrame w : Fin (k + p) → Par k × G) (parBasis k) i)) (Fin.cast (by omega : k + (p + k) = k + p + k) i)) = Fin.append A (Fin.append B C) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      have h4 : Fin.cast (by omega : k + (p + k) = k + p + k) (Fin.castAdd (p + k) i) = Fin.castAdd k (Fin.castAdd p i) := Fin.ext rfl
      simp only [h4, appendFrame, partFrame, Fin.append_left]
      rfl
    · rw [Fin.append_right]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have h4 : Fin.cast (by omega : k + (p + k) = k + p + k) (Fin.natAdd k (Fin.castAdd k j)) = Fin.castAdd k (Fin.natAdd k j) := Fin.ext rfl
        simp only [h4, appendFrame, partFrame, Fin.append_left, Fin.append_right]
        rfl
      · have h4 : Fin.cast (by omega : k + (p + k) = k + p + k) (Fin.natAdd k (Fin.natAdd p j)) = Fin.natAdd (k + p) j := Fin.ext (by simp; omega)
        simp only [h4, appendFrame, Fin.append_right]
        rfl
  rw [h3] at h2
  have h5 : appendFrame (parBasis k : Fin k → Par k) (partFrame w : Fin (k + p) → Par k × G) = Fin.append A (Fin.append C B) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [appendFrame, Fin.append_left]; rfl
    · simp only [appendFrame, Fin.append_right]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [partFrame, Fin.append_left]; rfl
      · simp only [partFrame, Fin.append_right]; rfl
  have h6 := ((isFrame_full t).prod h').signed hε
  rw [one_mul, h5] at h6
  exact posFrames_eq_of_isFrame h2.swap ((congrArg (· * s) he) ▸ h6)

/-- A frame with a sign is determined by the positive frames. -/
theorem IsFrame.of_posFrames_eq {S : Sheet E m} {y y' : E} {v : Fin m → E} {s : ℝ} (h : S.IsFrame y v s) (hs : s = 1 ∨ s = -1) (hy' : y' ∈ S.carrier) (he : S.posFrames y = S.posFrames y') : S.IsFrame y' v s := by
  have k1 : ∀ {S' : Sheet E m} {z : E}, S'.IsFrame z v 1 → v ∈ S'.posFrames z := fun {S' z} h1 => by
    obtain ⟨_, u, hu, hz, L, hL, hv⟩ := h1
    exact ⟨u, hu, hz, L, by rwa [one_mul] at hL, funext hv⟩
  rcases hs with rfl | rfl
  · exact isFrame_of_mem_posFrames (he ▸ k1 h)
  · have hε : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
    have h1 := h.signed hε
    rw [neg_one_mul, neg_neg] at h1
    have h2 := k1 h1
    rw [posFrames_signed_neg h.mem, he, ← posFrames_signed_neg hy'] at h2
    obtain ⟨u, hu, hz, L, hL, hv⟩ := h2
    exact ⟨rfl, u, hu, hz, L, hL, fun i => congrFun hv i⟩

variable [MeasurableSpace (Par k × G)] [BorelSpace (Par k × G)]

theorem measurableSet_prod_borel {V : Set (Par k)} (hV : MeasurableSet V) {K : Set G} (hK : @MeasurableSet G (borel G) K) : MeasurableSet (V ×ˢ K) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact (continuous_fst.measurable hV).inter (continuous_snd.measurable hK)

open Classical in
set_option maxHeartbeats 1600000 in
-- the product of the sheets has two forms of the dimension
/-- **The exchange of the first coordinate**, near one point. -/
theorem exists_integ_shift (S : Sheet (Par k × G) (k + p)) {t₀ : Par k} {g₀ : G} {W₁ : Set (Par k)} {W₂ : Set G} (hW₁ : W₁ ∈ 𝓝 t₀) (hW₂ : W₂ ∈ 𝓝 g₀)
    (hsh : ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ g ∈ W₂, ((t, g) ∈ S.carrier ↔ (t', g) ∈ S.carrier) ∧ S.posFrames (t, g) = S.posFrames (t', g)) (hinj : ∀ u ∈ S.dom, Function.Injective (S.dφ u)) (h₀ : (t₀, g₀) ∈ S.carrier) (hr : ∀ᶠ z in 𝓝 (t₀, g₀), z ∈ S.carrier → S.RegularAt z) :
    ∃ A ∈ 𝓝 t₀, ∃ B ∈ 𝓝 g₀, ∀ {ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ} {β : G → G [⋀^Fin p]→ₗ[ℝ] ℝ} {V V' : Set (Par k)} {K : Set G}, V ⊆ A → V' ⊆ A → K ⊆ B → MeasurableSet V → MeasurableSet V' → @MeasurableSet G (borel G) K →
      IntegrableOn (S.dens (extProd rfl ϑ β)) (S.par (V ×ˢ K)) → IntegrableOn (S.dens (extProd rfl ϑ β)) (S.par (V' ×ˢ K)) → IntegrableOn ((full k).dens ϑ) ((full k).par V) → IntegrableOn ((full k).dens ϑ) ((full k).par V') →
        S.integ (extProd rfl ϑ β) (V ×ˢ K) * (full k).integ ϑ V' = S.integ (extProd rfl ϑ β) (V' ×ˢ K) * (full k).integ ϑ V := by
  let 𝔅 : MeasurableSpace (Par k × (Par k × G)) := borel _
  have h𝔅 : BorelSpace (Par k × (Par k × G)) := ⟨rfl⟩
  let _ : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  have hε : (-1 : ℝ) ^ (p * k) = 1 ∨ (-1 : ℝ) ^ (p * k) = -1 := neg_one_pow_eq_or ℝ _
  -- the weighted oriented tangents
  have key : ∀ t ∈ interior W₁, ∀ g ∈ interior W₂, ∀ t' ∈ interior W₁, ((t, g) ∈ S.carrier → S.RegularAt (t, g)) → ((t, g) ∈ S.carrier) →
      tangentWeight (fun _ : Unit => ((S.prod (full k)).map (shiftE k G)).cast (Nat.add_comm (k + p) k)) (fun _ => 1) (t, (t', g)) = tangentWeight (fun _ : Unit × Unit => ((full k).prod S).signed hε) (fun _ => 1 * 1) (t, (t', g)) := by
    intro t ht g hg t' ht' h1 h2
    have h3 := hsh t (interior_subset ht) t' (interior_subset ht') g (interior_subset hg)
    obtain ⟨w, s, hs, h4⟩ := S.exists_shift_frame isOpen_interior isOpen_interior (fun a ha b hb c hc => ((hsh a (interior_subset ha) b (interior_subset hb) c (interior_subset hc)).1.1)) hinj (z := (t, g)) ⟨ht, hg⟩ (h1 h2)
    have h5 : S.IsFrame (t', g) (partFrame w) s :=
       h4.of_posFrames_eq hs (h3.1.1 h2) h3.2
    have h7 := posFrames_shift h4 h5 hε rfl
    have c1 : (t, (t', g)) ∈ (((S.prod (full k)).map (shiftE k G)).cast (Nat.add_comm (k + p) k)).carrier := by
      rw [carrier_cast, carrier_map, carrier_prod, carrier_full]
      exact ⟨((t, g), t'), ⟨h2, mem_univ _⟩, rfl⟩
    have c2 : (t, (t', g)) ∈ (((full k).prod S).signed hε).carrier := by
      change _ ∈ ((full k).prod S).carrier
      rw [carrier_prod, carrier_full]
      exact ⟨mem_univ _, h3.1.1 h2⟩
    funext T
    unfold tangentWeight
    rw [Fintype.sum_unique, Fintype.sum_unique, h7, mul_one]
    exact if_congr (and_congr_left fun _ => iff_of_true c1 c2) rfl rfl
  obtain ⟨Z₁, hZ₁, Z₀, hZ₀, main⟩ := exists_sum_integ_swap (shiftE k G) (Nat.add_comm (k + p) k) (fun _ : Unit => S) (fun _ => 1) (fun _ : Unit => full k) (fun _ => 1) (fun _ : Unit => S) (fun _ => 1) (x₀ := (t₀, g₀)) (t₀ := t₀) (z₁ := t₀) (z₀ := (t₀, g₀)) rfl
    (fun _ => hr.self_of_nhds h₀) (fun _ => regularAt_full t₀) (fun _ => hr.self_of_nhds h₀) (fun _ => one_pos) (fun _ => one_pos) hε
    (key t₀ (mem_interior_iff_mem_nhds.2 hW₁) g₀ (mem_interior_iff_mem_nhds.2 hW₂) t₀ (mem_interior_iff_mem_nhds.2 hW₁) hr.self_of_nhds h₀) (by
      have h1 : ∀ᶠ y : (Par k × G) × Par k in 𝓝 ((t₀, g₀), t₀), y.1 ∈ interior W₁ ×ˢ interior W₂ ∧ (y.1 ∈ S.carrier → S.RegularAt y.1) :=
        (show Tendsto Prod.fst (𝓝 ((t₀, g₀), t₀)) (𝓝 (t₀, g₀)) from continuousAt_fst).eventually (Filter.Eventually.and (show ∀ᶠ z in 𝓝 (t₀, g₀), z ∈ interior W₁ ×ˢ interior W₂ from prod_mem_nhds (interior_mem_nhds.2 hW₁) (interior_mem_nhds.2 hW₂)) hr)
      have h2 : ∀ᶠ y : (Par k × G) × Par k in 𝓝 ((t₀, g₀), t₀), y.2 ∈ interior W₁ := (show Tendsto Prod.snd (𝓝 ((t₀, g₀), t₀)) (𝓝 t₀) from continuousAt_snd).eventually (interior_mem_nhds.2 hW₁)
      filter_upwards [h1, h2] with y h3 h4 h5
      obtain ⟨_, h5⟩ := mem_iUnion.1 h5
      exact key _ h3.1.1 _ h3.1.2 _ h4 h3.2 h5)
  obtain ⟨A₂, hA₂, B₂, hB₂, hAB⟩ := mem_nhds_prod_iff.1 hZ₀
  refine ⟨Z₁ ∩ A₂, inter_mem hZ₁ hA₂, B₂, hB₂, fun {ϑ β V V' K} hV hV' hK mV mV' mK i1 i2 i3 i4 => ?_⟩
  have hform : ∀ (y : Par k × G) (t : Par k), ((extProd rfl ϑ (extProd rfl ϑ β) (shiftE k G (y, t))).compLinearMap (shiftE k G : (Par k × G) × Par k →ₗ[ℝ] Par k × (Par k × G))).domDomCongr (finCongr (Nat.add_comm (k + p) k).symm) = (-1 : ℝ) ^ (k * p) • extProd rfl (extProd rfl ϑ β) ϑ (y, t) := by
    intro y t
    let a := (ϑ y.1).compLinearMap (LinearMap.fst ℝ (Par k) G ∘ₗ LinearMap.fst ℝ (Par k × G) (Par k))
    let κ := (ϑ t).compLinearMap (LinearMap.snd ℝ (Par k × G) (Par k))
    let b := (β y.2).compLinearMap (LinearMap.snd ℝ (Par k) G ∘ₗ LinearMap.fst ℝ (Par k × G) (Par k))
    have e1 : (extProd rfl ϑ (extProd rfl ϑ β) (shiftE k G (y, t))).compLinearMap (shiftE k G : (Par k × G) × Par k →ₗ[ℝ] Par k × (Par k × G)) = altWedge a (altWedge κ b) := by
      refine (altWedge_compLinearMap _ _ _).trans (congrArg (altWedge a) ?_)
      exact altWedge_compLinearMap ((ϑ t).compLinearMap (LinearMap.fst ℝ (Par k) G)) ((β y.2).compLinearMap (LinearMap.snd ℝ (Par k) G)) (LinearMap.snd ℝ (Par k) (Par k × G) ∘ₗ (shiftE k G : (Par k × G) × Par k →ₗ[ℝ] Par k × (Par k × G)))
    have e2 : extProd rfl (extProd rfl ϑ β) ϑ (y, t) = altWedge (altWedge a b) κ := congrArg (fun c => altWedge c κ) (altWedge_compLinearMap _ _ _)
    rw [e1, e2]
    exact altWedge_swap a κ b rfl _
  have h1 := main (η := extProd rfl ϑ (extProd rfl ϑ β)) (ω := extProd rfl ϑ β) (ϑ := ϑ) (c := (-1 : ℝ) ^ (k * p)) (A₁ := V) (A₀ := V' ×ˢ K) (A := V ×ˢ K) (V := V') (hV.trans inter_subset_left) ((prod_mono (hV'.trans inter_subset_right) hK).trans hAB) mV (measurableSet_prod_borel mV' mK)
    (fun _ y _ t => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, ⟨h.2, h.1.2⟩⟩⟩) (fun _ y _ _ t _ => hform y t) (fun _ => i1) i4 (fun _ => integrableOn_prod i3 i2)
  rw [Fintype.sum_unique, Fintype.sum_unique, integ_prod, mul_comm k p] at h1
  have h2 : (-1 : ℝ) ^ (p * k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 := mul_left_cancel₀ h2 h1
  linarith

end Sheet

end

end SFT
